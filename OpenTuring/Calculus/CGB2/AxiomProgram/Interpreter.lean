/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under the Apache License, Version 2.0. See OpenTuring/NOTICE.md.
-/
module

public import OpenTuring.RegisterMachine.Tree.Tokens
public import OpenTuring.RegisterMachine.Tree.Exit

/-! Symbolic execution of the enumerator's axiom tokens. -/

@[expose] public section

namespace OpenTuring.Calculus.CGB2.AxiomProgram

open OpenTuring.RegisterMachine (ProgramTree)

inductive AxAtom : Type
  | inc1 | p0 | ph | pd | pa | opI | unpH | a7Head | aToT | gate
  deriving DecidableEq, Repr

structure AxState (A : Type u) where
  np : A
  t : A
  stk : List A
  w0 : A
  a : A
  d : A
  h : A
  s1 : A
  s2 : A
  pl : A

/-- Operations supplied by a realization of the enumerator arithmetic. -/
structure AxOps (A : Type u) where
  zero : A
  inc : A → A
  add : A → A → A
  first : A → A
  second : A → A
  implies : A → A → A

variable {A : Type u}

variable [DecidableEq A] (ops : AxOps A)

def stepNormal (s : AxState A) : AxAtom → Option (AxState A)
  | .inc1 => some { s with t := ops.inc s.t }
  | .p0 => if s.s1 = ops.zero ∧ s.s2 = ops.zero then some { s with stk := s.t :: s.stk, t := ops.zero } else none
  | .ph => if s.s1 = ops.zero ∧ s.s2 = ops.zero then some { s with stk := s.t :: s.stk, t := s.h } else none
  | .pd => if s.s1 = ops.zero ∧ s.s2 = ops.zero then some { s with stk := s.t :: s.stk, t := s.d } else none
  | .pa => if s.s1 = ops.zero ∧ s.s2 = ops.zero then some { s with stk := s.t :: s.stk, t := s.a } else none
  | .opI =>
    if s.s1 = ops.zero ∧ s.s2 = ops.zero then
      match s.stk with
      | top :: rest => some { s with t := ops.implies top s.t, stk := rest }
      | [] => none
    else none
  | .unpH =>
    if s.s1 = ops.zero ∧ s.s2 = ops.zero then some { s with h := ops.add s.h (ops.first s.pl), pl := ops.second s.pl } else none
  | .a7Head =>
    if s.s1 = ops.zero ∧ s.s2 = ops.zero then
      let d' := ops.add s.d (ops.first s.pl)
      some { s with d := d', t := ops.implies s.t d', pl := ops.second s.pl }
    else none
  | .aToT => if s.s1 = ops.zero ∧ s.s2 = ops.zero then some { s with s1 := s.a, s2 := s.a, a := ops.zero } else none
  | .gate => none

def execute : List AxAtom → AxState A → Option (ProgramTree.Exit × AxState A)
  | [], s => some (.norm, s)
  | [.gate], s =>
    if s.a = ops.zero ∧ s.s1 = s.s2 then
      some (if s.s1 = s.d then .norm else .brk 1, { s with
        t := if s.s1 = s.h then ops.zero else s.t,
        d := ops.zero, h := ops.zero, s1 := ops.zero, s2 := ops.zero })
    else none
  | a :: xs, s => (stepNormal ops s a).bind fun s' => execute xs s'

theorem execute_cons_cons (a b : AxAtom) (xs : List AxAtom) (s : AxState A) :
    execute ops (a :: b :: xs) s = (stepNormal ops s a).bind fun s' =>
      execute ops (b :: xs) s' := by
  cases a <;> rfl

theorem execute_append_split (xs ys : List AxAtom) (hxs : xs ≠ []) (hys : ys ≠ [])
    (s : AxState A) (res : ProgramTree.Exit × AxState A) (h : execute ops (xs ++ ys) s = some res) :
    ∃ smid, execute ops xs s = some (.norm, smid) ∧ execute ops ys smid = some res := by
  induction xs generalizing s with
  | nil => exact absurd rfl hxs
  | cons a xs ih =>
    cases xs with
    | nil =>
      cases ys with
      | nil => exact absurd rfl hys
      | cons y ys' =>
        simp only [List.singleton_append, execute, Option.bind_eq_some_iff] at h
        rcases h with ⟨smid, ha, hrest⟩
        refine ⟨smid, ?_, hrest⟩
        cases a <;> simp_all [execute, stepNormal]
    | cons b xs' =>
      simp only [List.cons_append, execute, Option.bind_eq_some_iff] at h ⊢
      rcases h with ⟨s1, ha, hrest⟩
      rcases ih (by simp) s1 hrest with ⟨smid, h1, h2⟩
      exact ⟨smid, ⟨s1, ha, h1⟩, h2⟩

theorem execute_cons_of_ne_gate {a : AxAtom} (ha : a ≠ .gate) (xs : List AxAtom)
    (s : AxState A) : execute ops (a :: xs) s = (stepNormal ops s a).bind (execute ops xs) := by
  cases a <;> first | contradiction | rfl

/-- A gate-free prefix can be evaluated before any suffix, including an empty suffix. -/
theorem execute_append (xs ys : List AxAtom) (live : xs.all (· != .gate) = true)
    (s : AxState A) : execute ops (xs ++ ys) s =
      (execute ops xs s).bind fun result => execute ops ys result.2 := by
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.all_cons, Bool.and_eq_true, bne_iff_ne] at live
    simp only [List.cons_append, execute_cons_of_ne_gate ops live.1, Option.bind_assoc]
    rw [show execute ops (xs ++ ys) = _ from funext (ih live.2)]

theorem execute_exit_ne_cont_halt (xs : List AxAtom) (s : AxState A)
    (ex : ProgramTree.Exit) (s' : AxState A) (h : execute ops xs s = some (ex, s')) :
    (∀ d, ex ≠ .cont d) ∧ (∀ d, ex ≠ .contBrk d) ∧ ex ≠ .halt ∧ (∀ d, ex = .brk d → d = 1) := by
  induction xs generalizing s with
  | nil =>
    simp only [execute, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩
    exact ⟨(fun _ hc => by cases hc), (fun _ hc => by cases hc), (fun hc => by cases hc),
      (fun _ hb => by cases hb)⟩
  | cons a xs ih =>
    cases xs with
    | nil =>
      cases a
      case gate =>
        dsimp only [execute] at h
        by_cases hc0 : s.a = ops.zero ∧ s.s1 = s.s2
        · rw [ite_eq_left hc0] at h
          simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩
          by_cases hd : s.s1 = s.d
          · rw [ite_eq_left hd]; exact ⟨(fun _ hc => by cases hc), (fun _ hc => by cases hc),
              (fun hc => by cases hc), (fun _ hb => by cases hb)⟩
          · rw [ite_eq_right hd]; exact ⟨(fun _ hc => by cases hc), (fun _ hc => by cases hc),
              (fun hc => by cases hc), (fun _ hb => by cases hb; rfl)⟩
        · rw [ite_eq_right hc0] at h; cases h
      all_goals
        simp only [execute] at h
        rcases Option.bind_eq_some_iff.mp h with ⟨_, _, h1⟩
        simp only [Option.some.injEq, Prod.mk.injEq] at h1; rcases h1 with ⟨rfl, _⟩
        exact ⟨(fun _ hc => by cases hc), (fun _ hc => by cases hc), (fun hc => by cases hc),
          (fun _ hb => by cases hb)⟩
    | cons b xs' =>
      rw [execute_cons_cons ops] at h
      rcases Option.bind_eq_some_iff.mp h with ⟨s1, _, h1⟩
      exact ih s1 h1

variable {R : Nat} (atomTree : AxAtom → ProgramTree R)

def recognizeAxAtom (tree : ProgramTree R) : Option AxAtom :=
  [.inc1, .p0, .ph, .pd, .pa, .opI, .unpH, .a7Head, .aToT, .gate].find?
    fun atom => decide (atomTree atom = tree)

theorem recognizeAxAtom_sound {tree : ProgramTree R} {atom : AxAtom}
    (recognized : recognizeAxAtom atomTree tree = some atom) : atomTree atom = tree := by
  unfold recognizeAxAtom at recognized
  exact of_decide_eq_true (List.find?_some (p := fun a => decide (atomTree a = tree)) recognized)

/-- Interpret a successfully decoded tree in any execution relation which
realizes each token and composes the two possible axiom-generator exits. -/
theorem parse_sound
    (runs : ProgramTree R → AxState A → ProgramTree.Exit → AxState A → Prop)
    (normal : ∀ {atom s next}, atom ≠ .gate → stepNormal ops s atom = some next →
      runs (atomTree atom) s .norm next)
    (gate : ∀ {s next ex}, execute ops [.gate] s = some (ex, next) →
      runs (atomTree .gate) s ex next)
    (sequenceNormal : ∀ {n left right s mid next},
      runs left s .norm mid → runs right mid .norm next →
      runs (.node n left right) s .norm next)
    (sequenceBreak : ∀ {n left right s mid next},
      runs left s .norm mid → runs right mid (.brk 1) next →
      runs (.node n left right) s (.brk 1) next)
    {tree : ProgramTree R} {xs : List AxAtom} {s next : AxState A} {ex : ProgramTree.Exit}
    (parsed : ProgramTree.tokenize (recognizeAxAtom atomTree) tree = some xs) (ran : execute ops xs s = some (ex, next)) :
    runs tree s ex next := by
  refine (ProgramTree.tokenize_induction (recognizeAxAtom atomTree) (P := fun tree tokens =>
    ∀ {s next ex}, execute ops tokens s = some (ex, next) → runs tree s ex next) ?_ ?_ parsed) ran
  · intro tree atom recognized s next ex ran
    rw [← recognizeAxAtom_sound atomTree recognized]
    by_cases eq : atom = .gate
    · subst atom
      exact gate ran
    · have singleton :
          execute ops [atom] s = (stepNormal ops s atom).bind (fun x => some (.norm, x)) := by
        cases atom <;> first | contradiction | rfl
      rw [singleton] at ran
      obtain ⟨mid, transition, outcome⟩ := Option.bind_eq_some_iff.mp ran
      simp only [Option.some.injEq, Prod.mk.injEq] at outcome
      rcases outcome with ⟨rfl, rfl⟩
      exact normal eq transition
  · intro n left right xs ys _ leftParsed rightParsed leftSound rightSound s next ex ran
    obtain ⟨mid, leftRan, rightRan⟩ :=
      execute_append_split ops xs ys (ProgramTree.tokenize_ne_nil leftParsed)
        (ProgramTree.tokenize_ne_nil rightParsed) s (ex, next) ran
    have leftExec := leftSound leftRan
    have rightExec := rightSound rightRan
    obtain ⟨notCont, notContBrk, notHalt, breakOne⟩ :=
      execute_exit_ne_cont_halt ops ys mid ex next rightRan
    cases ex with
    | norm => exact sequenceNormal leftExec rightExec
    | brk d =>
      have depth := breakOne d rfl
      subst d
      exact sequenceBreak leftExec rightExec
    | cont d => exact (notCont d rfl).elim
    | contBrk d => exact (notContBrk d rfl).elim
    | halt => exact (notHalt rfl).elim

end OpenTuring.Calculus.CGB2.AxiomProgram
