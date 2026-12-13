/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import OpenTuring.RegisterMachine.Tree
public import OpenTuring.RegisterMachine.Tree.Exit
import Mathlib.Data.List.Induction
import Mathlib.Data.List.Basic

/-! Paths, scoped exits, and instruction locations in structured register programs. -/

@[expose] public section

namespace OpenTuring.RegisterMachine.ProgramTree

/-- Follow a path of child choices from the root (false for left, true for right). -/
def subtree {R : ℕ} (t : ProgramTree R) : List Bool → Option (ProgramTree R)
  | [] => some t
  | false :: p => match t with | .node _ l _ => subtree l p | .leaf _ => none
  | true :: p => match t with | .node _ _ r => subtree r p | .leaf _ => none

/-- Program counter reached by an exit from the subtree at the given path. -/
def exitTarget {R : ℕ} (root : ProgramTree R) (pref : List Bool) : Exit → Option (Fin root.size)
  | .halt => none
  | .norm => (root.afterPath pref).bind fun k => if h : k < root.size then some ⟨k, h⟩ else none
  | .brk d => (ProgramTree.cutPath pref false d).bind fun sc =>
      (root.afterPath sc).bind fun k => if h : k < root.size then some ⟨k, h⟩ else none
  | .cont d => (ProgramTree.cutPath pref true d).bind fun sc =>
      (root.locate sc).bind fun k => if h : k < root.size then some ⟨k, h⟩ else none
  | .contBrk d => (ProgramTree.cutPath pref true d).bind fun sc =>
      (root.afterPath sc).bind fun k => if h : k < root.size then some ⟨k, h⟩ else none

theorem size_pos {R : ℕ} (t : ProgramTree R) (hw : t.wellFormed = true) :
    0 < t.size := by
  induction t with
  | leaf _ => simp [ProgramTree.size]
  | node n l r ihl _ =>
    simp only [ProgramTree.wellFormed, Bool.and_eq_true, beq_iff_eq] at hw
    have hl := ihl hw.1.2
    simp only [ProgramTree.size]
    omega

theorem subtree_append_node {R : ℕ} (root l r : ProgramTree R) (n : ℕ) (pref : List Bool)
    (h : subtree root pref = some (.node n l r)) :
    subtree root (pref ++ [false]) = some l ∧ subtree root (pref ++ [true]) = some r := by
  induction pref generalizing root with
  | nil =>
    simp only [subtree, Option.some.injEq] at h
    subst h
    simp [subtree]
  | cons b p ih =>
    cases root with
    | leaf _ => cases b <;> simp [subtree] at h
    | node m rl rr =>
      cases b
      · simp only [subtree, List.cons_append] at h ⊢
        exact ih rl h
      · simp only [subtree, List.cons_append] at h ⊢
        exact ih rr h

theorem locate_subtree_node {R : ℕ} (root l r : ProgramTree R) (n : ℕ) (pref : List Bool)
    (b k : ℕ) (hsub : subtree root pref = some (.node n l r))
    (hloc : root.locate pref b = some k) :
    root.locate (pref ++ [false]) b = some k ∧
    root.locate (pref ++ [true]) b = some (k + l.size) := by
  induction pref generalizing root b with
  | nil =>
    simp only [subtree, Option.some.injEq] at hsub
    subst hsub
    simp only [ProgramTree.locate, Option.some.injEq] at hloc
    subst hloc
    simp [ProgramTree.locate]
  | cons c p ih =>
    cases root with
    | leaf _ => cases c <;> simp [subtree] at hsub
    | node m rl rr =>
      cases c
      · simp only [subtree] at hsub
        simp only [ProgramTree.locate, List.cons_append] at hloc ⊢
        exact ih rl b hsub hloc
      · simp only [subtree] at hsub
        simp only [ProgramTree.locate, List.cons_append] at hloc ⊢
        exact ih rr (b + rl.size) hsub hloc

theorem locate_lt_size {R : ℕ} (root : ProgramTree R) (hw : root.wellFormed = true)
    (path : List Bool) (b k : ℕ) (hloc : root.locate path b = some k) :
    b ≤ k ∧ k < b + root.size := by
  induction path generalizing root b with
  | nil =>
    simp only [ProgramTree.locate, Option.some.injEq] at hloc
    subst hloc
    exact ⟨Nat.le_refl _, Nat.lt_add_of_pos_right (size_pos root hw)⟩
  | cons c p ih =>
    cases root with
    | leaf op =>
      simp only [ProgramTree.locate] at hloc
      split at hloc
      · simp only [Option.some.injEq] at hloc
        subst hloc
        simp [ProgramTree.size]
      · cases hloc
    | node n l r =>
      simp only [ProgramTree.wellFormed, Bool.and_eq_true, beq_iff_eq] at hw
      cases c
      · simp only [ProgramTree.locate] at hloc
        rcases ih l hw.1.2 b hloc with ⟨h1, h2⟩
        simp only [ProgramTree.size]
        omega
      · simp only [ProgramTree.locate] at hloc
        rcases ih r hw.2 (b + l.size) hloc with ⟨h1, h2⟩
        simp only [ProgramTree.size]
        omega

private theorem nthSiteAux_of_subtree_leaf {R : ℕ} (root : ProgramTree R) (hw : root.wellFormed =
    true)
    (op : DAGPrim R) (b i : ℕ) (revPre pref : List Bool)
    (hsub : subtree root pref = some (.leaf op))
    (hloc : root.locate pref b = some i) :
    root.nthSiteAux (i - b) revPre = some (revPre.reverse ++ pref, op) := by
  induction pref generalizing root b revPre with
  | nil =>
    simp only [subtree, Option.some.injEq] at hsub
    subst hsub
    simp only [ProgramTree.locate, Option.some.injEq] at hloc
    subst hloc
    simp [ProgramTree.nthSiteAux]
  | cons c p ih =>
    cases root with
    | leaf _ => cases c <;> simp [subtree] at hsub
    | node n l r =>
      simp only [ProgramTree.wellFormed, Bool.and_eq_true, beq_iff_eq] at hw
      cases c
      · simp only [subtree] at hsub
        simp only [ProgramTree.locate] at hloc
        rcases locate_lt_size l hw.1.2 p b i hloc with ⟨hle, hlt⟩
        have hlt' : i - b < l.size := by omega
        simp only [ProgramTree.nthSiteAux, hlt', ↓reduceIte]
        have hrec := ih l hw.1.2 b (false :: revPre) hsub hloc
        simpa [List.reverse_cons, List.append_assoc] using hrec
      · simp only [subtree] at hsub
        simp only [ProgramTree.locate] at hloc
        rcases locate_lt_size r hw.2 p (b + l.size) i hloc with ⟨hle, hlt⟩
        have hnlt : ¬ (i - b < l.size) := by omega
        simp only [ProgramTree.nthSiteAux, hnlt, ↓reduceIte]
        have hsub_eq : i - b - l.size = i - (b + l.size) := by omega
        rw [hsub_eq]
        have hrec := ih r hw.2 (b + l.size) (true :: revPre) hsub hloc
        simpa [List.reverse_cons, List.append_assoc] using hrec

/-- Locate a leaf in the numbered program using its path from the root. -/
theorem nthSite_of_subtree_leaf {R : Nat} {t : ProgramTree R} (hw : t.wellFormed = true)
    {op : DAGPrim R} {path : List Bool} {i : Nat}
    (sub : t.subtree path = some (.leaf op)) (loc : t.locate path 0 = some i) :
    t.nthSite i = some (path, op) := by
  simpa [nthSite] using nthSiteAux_of_subtree_leaf t hw op 0 i [] path sub loc

theorem locate_append_false_eq {R : ℕ} (t : ProgramTree R) (p : List Bool) (b : ℕ) :
    t.locate (p ++ [false]) b = t.locate p b := by
  induction t generalizing p b with
  | leaf op =>
    cases p <;> simp [ProgramTree.locate]
  | node n l r ihl ihr =>
    cases p with
    | nil => simp [ProgramTree.locate]
    | cons c p' =>
      cases c <;> simp [ProgramTree.locate, ihl, ihr]

theorem afterPath_append_true {R : ℕ} (t : ProgramTree R) (pref : List Bool) :
    t.afterPath (pref ++ [true]) = t.afterPath pref := by
  simp only [ProgramTree.afterPath, ProgramTree.succPath, List.reverse_append, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.singleton_append, ProgramTree.succPathRev]
  cases h : ProgramTree.succPathRev pref.reverse with
  | none => simp
  | some q =>
    simp only [Option.map_some, Option.bind_some, List.reverse_cons]
    exact locate_append_false_eq t q.reverse 0

theorem afterPath_append_false {R : ℕ} (t : ProgramTree R) (pref : List Bool) :
    t.afterPath (pref ++ [false]) = t.locate (pref ++ [true]) 0 := by
  simp [ProgramTree.afterPath, ProgramTree.succPath, ProgramTree.succPathRev]

theorem cutPath_append_false_one (pref : List Bool) :
    ProgramTree.cutPath (pref ++ [false]) false 1 = some pref := by
  simp [ProgramTree.cutPath, ProgramTree.cutPathRev]

theorem cutPath_append_false_succ (pref : List Bool) (d : ℕ) :
    ProgramTree.cutPath (pref ++ [false]) false (d + 2) = ProgramTree.cutPath pref false (d + 1) := by
  simp [ProgramTree.cutPath, ProgramTree.cutPathRev]

theorem cutPath_append_false_true (pref : List Bool) (d : ℕ) :
    ProgramTree.cutPath (pref ++ [false]) true (d + 1) = ProgramTree.cutPath pref true (d + 1) := by
  simp [ProgramTree.cutPath, ProgramTree.cutPathRev]

theorem cutPath_append_true_one (pref : List Bool) :
    ProgramTree.cutPath (pref ++ [true]) true 1 = some pref := by
  simp [ProgramTree.cutPath, ProgramTree.cutPathRev]

theorem cutPath_append_true_succ (pref : List Bool) (d : ℕ) :
    ProgramTree.cutPath (pref ++ [true]) true (d + 2) = ProgramTree.cutPath pref true (d + 1) := by
  simp [ProgramTree.cutPath, ProgramTree.cutPathRev]

theorem cutPath_append_true_false (pref : List Bool) (d : ℕ) :
    ProgramTree.cutPath (pref ++ [true]) false (d + 1) = ProgramTree.cutPath pref false (d + 1) := by
  simp [ProgramTree.cutPath, ProgramTree.cutPathRev]

theorem exitTarget_norm_append_false {R : ℕ} {root l r : ProgramTree R} {n : ℕ}
    (hw : root.wellFormed = true) (pref : List Bool)
    (hsub : subtree root pref = some (.node n l r))
    (entryPC : Fin root.size) (hloc : root.locate pref 0 = some entryPC.val) :
    ∃ rPC : Fin root.size,
      root.locate (pref ++ [true]) 0 = some rPC.val ∧
      rPC.val = entryPC.val + l.size ∧
      exitTarget root (pref ++ [false]) .norm = some rPC := by
  have hlt_locs := locate_subtree_node root l r n pref 0 entryPC.val hsub hloc
  rcases locate_lt_size root hw (pref ++ [true]) 0 _ hlt_locs.2 with ⟨_, hlt⟩
  have hlt' : entryPC.val + l.size < root.size := by omega
  refine ⟨⟨entryPC.val + l.size, hlt'⟩, hlt_locs.2, rfl, ?_⟩
  simp [exitTarget, afterPath_append_false, hlt_locs.2, hlt']

theorem exitTarget_cont_one_append_true {R : ℕ} (root : ProgramTree R) (pref : List Bool)
    (entryPC : Fin root.size) (hloc : root.locate pref 0 = some entryPC.val) :
    exitTarget root (pref ++ [true]) (.cont 1) = some entryPC := by
  simp only [exitTarget, cutPath_append_true_one, Option.bind_some, hloc,
    entryPC.isLt, ↓reduceDIte]

/-- Break and continue depths that the enclosing path must provide. -/
def requiredDepths {R : ℕ} : ProgramTree R → ℕ × ℕ
  | .leaf op =>
    match op with
    | .inc _ => (1, 0)
    | .dec _ => (2, 0)
    | .clrDec _ => (1, 0)
    | .decCont1 _ => (1, 2)
    | .jmpSib => (1, 0)
    | .jmpLR => (0, 0)
    | .jmpRZ => (1, 2)
    | .breakTo d => (d + 1, 0)
    | .continueTo d => (0, d)
    | .incContinue _ d => (0, d)
    | .incBreak _ d => (d + 1, 0)
    | .halt => (0, 0)
  | .node _ l r =>
    let (lb, lc) := requiredDepths l
    let (rb, rc) := requiredDepths r
    (max (lb - 1) rb, max lc (rc - 1))

theorem requiredDepths_le_of_subtree {R : ℕ} (root u : ProgramTree R) (pref : List Bool)
    (b₀ c₀ : ℕ) (hsub : subtree root pref = some u)
    (hb : (requiredDepths root).1 ≤ b₀) (hc : (requiredDepths root).2 ≤ c₀) :
    (requiredDepths u).1 ≤ b₀ + pref.count false ∧ (requiredDepths u).2 ≤ c₀ + pref.count true := by
  induction pref generalizing root b₀ c₀ with
  | nil =>
    simp only [subtree, Option.some.injEq] at hsub
    subst hsub
    exact ⟨hb, hc⟩
  | cons x p ih =>
    cases root with
    | leaf _ => cases x <;> simp [subtree] at hsub
    | node _ l r =>
      simp only [requiredDepths] at hb hc
      cases x
      · simp only [subtree] at hsub
        have hl := ih l (b₀ + 1) c₀ hsub (by omega) (by omega)
        simpa [List.count_cons, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hl
      · simp only [subtree] at hsub
        have hr := ih r b₀ (c₀ + 1) hsub (by omega) (by omega)
        simpa [List.count_cons, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hr

theorem subtree_append_exists {R : ℕ} (root u : ProgramTree R) (p : List Bool) (x : Bool)
    (hsub : subtree root (p ++ [x]) = some u) :
    ∃ n l r, subtree root p = some (.node n l r) := by
  induction p generalizing root with
  | nil =>
    cases root with
    | leaf _ => cases x <;> simp [subtree] at hsub
    | node n l r => exact ⟨n, l, r, rfl⟩
  | cons c p' ih =>
    cases root with
    | leaf _ => cases c <;> simp [subtree] at hsub
    | node n l r =>
      cases c <;> simp only [List.cons_append, subtree] at hsub ⊢
      · exact ih l hsub
      · exact ih r hsub

theorem locate_of_subtree {R : ℕ} (root u : ProgramTree R) (p : List Bool) (b : ℕ)
    (hsub : subtree root p = some u) : ∃ k, root.locate p b = some k := by
  induction p generalizing root b with
  | nil => exact ⟨b, by simp [ProgramTree.locate]⟩
  | cons c p' ih =>
    cases root with
    | leaf _ => cases c <;> simp [subtree] at hsub
    | node _ l r =>
      cases c <;> simp only [subtree, ProgramTree.locate] at hsub ⊢
      · exact ih l b hsub
      · exact ih r _ hsub

theorem afterPath_some_of_count_false {R : ℕ} (root u : ProgramTree R)
    (hw : root.wellFormed = true) (p : List Bool)
    (hsub : subtree root p = some u) (hcnt : 1 ≤ p.count false) :
    ∃ k, k < root.size ∧ root.afterPath p = some k := by
  induction p using List.reverseRecOn generalizing u with
  | nil => simp at hcnt
  | append_singleton pref x ih =>
    rcases subtree_append_exists root u pref x hsub with ⟨n, l, r, hnode⟩
    cases x
    · have hrt := (subtree_append_node root l r n pref hnode).2
      rcases locate_of_subtree root r (pref ++ [true]) 0 hrt with ⟨k, hloc⟩
      have hlt := (locate_lt_size root hw (pref ++ [true]) 0 k hloc).2
      simp only [Nat.zero_add] at hlt
      exact ⟨k, hlt, by simpa [afterPath_append_false] using hloc⟩
    · have hcnt' : 1 ≤ pref.count false := by
        simpa [List.count_append] using hcnt
      rcases ih (.node n l r) hnode hcnt' with ⟨k, hlt, ha⟩
      exact ⟨k, hlt, by simpa [afterPath_append_true] using ha⟩

theorem cutPath_false_one_some {R : ℕ} (root u : ProgramTree R) (p : List Bool)
    (hsub : subtree root p = some u) (hcnt : 1 ≤ p.count false) :
    ∃ sc usc, ProgramTree.cutPath p false 1 = some sc ∧ subtree root sc = some usc ∧
      sc.count false = p.count false - 1 := by
  induction p using List.reverseRecOn generalizing u with
  | nil => simp at hcnt
  | append_singleton pref x ih =>
    rcases subtree_append_exists root u pref x hsub with ⟨n, l, r, hnode⟩
    cases x
    · refine ⟨pref, .node n l r, cutPath_append_false_one pref, hnode, ?_⟩
      simp [List.count_append]
    · have hcnt' : 1 ≤ pref.count false := by
        simpa [List.count_append] using hcnt
      rcases ih (.node n l r) hnode hcnt' with ⟨sc, usc, hcut, hsc_sub, hsc_cnt⟩
      refine ⟨sc, usc, ?_, hsc_sub, ?_⟩
      · simpa [ProgramTree.cutPath, ProgramTree.cutPathRev] using hcut
      · simpa [List.count_append] using hsc_cnt

section ResolvedLeaf

variable {R : Nat} {root : ProgramTree R} {pref : List Bool} {pc : Fin root.size}
variable {Reg : Type*} {mapReg : Fin R → Reg}
variable {fallback : Program Reg (Fin root.size)} {reg : Fin R} {target : Fin root.size}
variable (formed : root.wellFormed = true)
variable (located : root.locate pref 0 = some pc.val)
include formed located

/-- The instruction at a located leaf is the resolution of that leaf and path. -/
theorem program_of_leaf {op : DAGPrim R} (leaf : root.subtree pref = some (.leaf op)) :
    root.programWithFallback mapReg fallback pc = (root.resolveSite mapReg (pref, op)).getD (fallback pc) := by
  simp only [programWithFallback, instruction?, nthSite_of_subtree_leaf formed leaf located, Option.bind_some]

theorem program_inc_of_leaf (leaf : root.subtree pref = some (.leaf (.inc reg)))
    (exit : root.exitTarget pref .norm = some target) :
    root.programWithFallback mapReg fallback pc = .inc (mapReg reg) target := by
  simp only [exitTarget, Option.bind_eq_some_iff] at exit
  obtain ⟨k, atTarget, bounded⟩ := exit
  split at bounded
  · rename_i bound
    cases bounded
    rw [program_of_leaf formed located leaf]
    simp [resolveSite, resolveWith, ← afterPath_eq, atTarget, bound]
  · cases bounded

theorem program_incContinue_of_leaf {depth : Nat}
    (leaf : root.subtree pref = some (.leaf (.incContinue reg depth)))
    (exit : root.exitTarget pref (.cont depth) = some target) :
    root.programWithFallback mapReg fallback pc = .inc (mapReg reg) target := by
  simp only [exitTarget, Option.bind_eq_some_iff] at exit
  obtain ⟨scope, cut, k, atTarget, bounded⟩ := exit
  split at bounded
  · rename_i bound
    cases bounded
    rw [program_of_leaf formed located leaf]
    simp [resolveSite, resolveWith, cut, atTarget, bound]
  · cases bounded

theorem program_incBreak_of_leaf {depth : Nat}
    (leaf : root.subtree pref = some (.leaf (.incBreak reg depth)))
    (exit : root.exitTarget pref (.brk depth) = some target) :
    root.programWithFallback mapReg fallback pc = .inc (mapReg reg) target := by
  simp only [exitTarget, Option.bind_eq_some_iff] at exit
  obtain ⟨scope, cut, k, atTarget, bounded⟩ := exit
  split at bounded
  · rename_i bound
    cases bounded
    rw [program_of_leaf formed located leaf]
    simp [resolveSite, resolveWith, ← afterPath_eq, cut, atTarget, bound]
  · cases bounded

theorem program_breakTo_of_leaf {depth : Nat}
    (leaf : root.subtree pref = some (.leaf (.breakTo depth)))
    (exit : root.exitTarget pref (.brk depth) = some target) :
    root.programWithFallback mapReg fallback pc = .jmp target := by
  simp only [exitTarget, Option.bind_eq_some_iff] at exit
  obtain ⟨scope, cut, k, atTarget, bounded⟩ := exit
  split at bounded
  · rename_i bound
    cases bounded
    rw [program_of_leaf formed located leaf]
    simp [resolveSite, resolveWith, ← afterPath_eq, cut, atTarget, bound]
  · cases bounded

theorem program_continueTo_of_leaf {depth : Nat}
    (leaf : root.subtree pref = some (.leaf (.continueTo depth)))
    (exit : root.exitTarget pref (.cont depth) = some target) :
    root.programWithFallback mapReg fallback pc = .jmp target := by
  simp only [exitTarget, Option.bind_eq_some_iff] at exit
  obtain ⟨scope, cut, k, atTarget, bounded⟩ := exit
  split at bounded
  · rename_i bound
    cases bounded
    rw [program_of_leaf formed located leaf]
    simp [resolveSite, resolveWith, cut, atTarget, bound]
  · cases bounded

theorem program_clrDec_of_leaf (leaf : root.subtree pref = some (.leaf (.clrDec reg)))
    (exit : root.exitTarget pref .norm = some target) :
    root.programWithFallback mapReg fallback pc = .decNZ (mapReg reg) target pc := by
  simp only [exitTarget, Option.bind_eq_some_iff] at exit
  obtain ⟨k, atTarget, bounded⟩ := exit
  split at bounded
  · rename_i bound
    cases bounded
    rw [program_of_leaf formed located leaf]
    simp [resolveSite, resolveWith, ← afterPath_eq, atTarget, bound, located, pc.isLt]
  · cases bounded

theorem program_halt_of_leaf (leaf : root.subtree pref = some (.leaf .halt)) :
    root.programWithFallback mapReg fallback pc = .halt := by
  rw [program_of_leaf formed located leaf]
  rfl

/-- The zero and positive successors of an ordinary decrement in a closed tree. -/
theorem program_dec_of_leaf (closed : root.requiredDepths = (0, 0))
    (leaf : root.subtree pref = some (.leaf (.dec reg))) :
    ∃ zeroTarget positive, root.exitTarget pref (.brk 1) = some zeroTarget ∧
      root.exitTarget pref .norm = some positive ∧
      root.programWithFallback mapReg fallback pc = .decNZ (mapReg reg) zeroTarget positive := by
  have depth := (requiredDepths_le_of_subtree root (.leaf (.dec reg)) pref 0 0 leaf
    (by simp [closed]) (by simp [closed])).1
  simp only [requiredDepths, Nat.zero_add] at depth
  obtain ⟨scope, body, cut, sub, count⟩ :=
    cutPath_false_one_some root (.leaf (.dec reg)) pref leaf (by omega)
  obtain ⟨zeroTarget, zeroBound, atZero⟩ :=
    afterPath_some_of_count_false root body formed scope sub (by omega)
  obtain ⟨positive, positiveBound, atPositive⟩ :=
    afterPath_some_of_count_false root (.leaf (.dec reg)) formed pref leaf (by omega)
  refine ⟨⟨zeroTarget, zeroBound⟩, ⟨positive, positiveBound⟩, ?_, ?_, ?_⟩
  · simp [exitTarget, cut, atZero, zeroBound]
  · simp [exitTarget, atPositive, positiveBound]
  · rw [program_of_leaf formed located leaf]
    simp [resolveSite, resolveWith, ← afterPath_eq, cut, atZero, atPositive, zeroBound, positiveBound]

/-- The zero and positive successors of a checked decrement-and-continue leaf. -/
theorem program_decCont1_of_leaf (leaf : root.subtree pref = some (.leaf (.decCont1 reg)))
    (resolved : root.instruction? mapReg pc.val = some (root.programWithFallback mapReg fallback pc)) :
    ∃ zeroTarget positive, root.exitTarget pref (.contBrk 2) = some zeroTarget ∧
      root.exitTarget pref (.cont 1) = some positive ∧
      root.programWithFallback mapReg fallback pc = .decNZ (mapReg reg) zeroTarget positive := by
  rw [instruction?, nthSite_of_subtree_leaf formed leaf located, Option.bind_some] at resolved
  simp only [resolveSite, resolveWith, ← afterPath_eq, Option.bind_eq_some_iff, Option.map_eq_some_iff] at resolved
  obtain ⟨zScope, cutZero, z, atZero, pScope, cutPositive, p, atPositive,
    zeroTarget, mkZero, positive, mkPositive, instruction⟩ := resolved
  refine ⟨zeroTarget, positive, ?_, ?_, instruction.symm⟩
  · simpa only [exitTarget, cutZero, atZero, Option.bind_some] using mkZero
  · simpa only [exitTarget, cutPositive, atPositive, Option.bind_some] using mkPositive

end ResolvedLeaf

end OpenTuring.RegisterMachine.ProgramTree
