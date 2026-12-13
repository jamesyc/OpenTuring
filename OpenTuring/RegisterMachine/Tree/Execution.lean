/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import OpenTuring.RegisterMachine.Tree.Navigation

/-! Composing subtree exits over a supplied reachability and halting semantics. -/

@[expose] public section

namespace OpenTuring.RegisterMachine.ProgramTree

universe u

variable {R : Nat} {root : ProgramTree R} {Regs : Type u}
variable (reaches : Fin root.size → Regs → Fin root.size → Regs → Prop)
  (halts : Fin root.size → Regs → Prop)

def exitRequirement (pref : List Bool) (entry : Fin root.size)
    (initial : Regs) (exit : Exit) (final : Regs) : Prop :=
  match exit with
  | .halt => halts entry initial
  | _ => ∀ target : Fin root.size, exitTarget root pref exit = some target →
      reaches entry initial target final

/-- Execution of a subtree at every occurrence in a fixed register tree. -/
def SubtreeExecution (tree : ProgramTree R) (initial : Regs) (exit : Exit) (final : Regs) : Prop :=
  ∀ (pref : List Bool) (entry : Fin root.size),
    subtree root pref = some tree →
    root.locate pref 0 = some entry.val →
    exitRequirement reaches halts pref entry initial exit final

namespace SubtreeExecution

variable {reaches halts}

theorem nodeLeftHalt {n : Nat} {l r : ProgramTree R}
    {regs₀ regs₁ : Regs} (hl : SubtreeExecution reaches halts l regs₀ .halt regs₁) :
    SubtreeExecution reaches halts (.node n l r) regs₀ .halt regs₁ := by
  intro pref k₀ hsub hloc
  exact hl (pref ++ [false]) k₀
    (ProgramTree.subtree_append_node root l r n pref hsub).1
    (ProgramTree.locate_subtree_node root l r n pref 0 k₀.val hsub hloc).1

theorem nodeLeftBrk1 {n : Nat} {l r : ProgramTree R}
    {regs₀ regs₁ : Regs} (hl : SubtreeExecution reaches halts l regs₀ (.brk 1) regs₁) :
    SubtreeExecution reaches halts (.node n l r) regs₀ .norm regs₁ := by
  intro pref k₀ hsub hloc tgt htgt
  apply hl (pref ++ [false]) k₀
    (ProgramTree.subtree_append_node root l r n pref hsub).1
    (ProgramTree.locate_subtree_node root l r n pref 0 k₀.val hsub hloc).1 tgt
  simpa [ProgramTree.exitTarget, ProgramTree.cutPath_append_false_one] using htgt

theorem nodeLeftBrkSucc {n d : Nat} {l r : ProgramTree R}
    {regs₀ regs₁ : Regs}
    (hl : SubtreeExecution reaches halts l regs₀ (.brk (d + 2)) regs₁) :
    SubtreeExecution reaches halts (.node n l r) regs₀ (.brk (d + 1)) regs₁ := by
  intro pref k₀ hsub hloc tgt htgt
  apply hl (pref ++ [false]) k₀
    (ProgramTree.subtree_append_node root l r n pref hsub).1
    (ProgramTree.locate_subtree_node root l r n pref 0 k₀.val hsub hloc).1
    tgt
  simpa [ProgramTree.exitTarget, ProgramTree.cutPath_append_false_succ] using htgt

theorem nodeLeftCont {n d : Nat} {l r : ProgramTree R}
    {regs₀ regs₁ : Regs} (hd : 0 < d)
    (hl : SubtreeExecution reaches halts l regs₀ (.cont d) regs₁) :
    SubtreeExecution reaches halts (.node n l r) regs₀ (.cont d) regs₁ := by
  intro pref k₀ hsub hloc tgt htgt
  apply hl (pref ++ [false]) k₀
    (ProgramTree.subtree_append_node root l r n pref hsub).1
    (ProgramTree.locate_subtree_node root l r n pref 0 k₀.val hsub hloc).1 tgt
  cases d with
  | zero => omega
  | succ d' => simpa [ProgramTree.exitTarget, ProgramTree.cutPath_append_false_true] using htgt

theorem nodeSeqHalt {n : Nat} {l r : ProgramTree R}
    {regs₀ regs₁ regs₂ : Regs}
    (hw : root.wellFormed = true)
    (prepend : ∀ {a b x y}, reaches a x b y → halts b y → halts a x)
    (hl : SubtreeExecution reaches halts l regs₀ .norm regs₁) (hr : SubtreeExecution reaches halts r regs₁ .halt regs₂) :
    SubtreeExecution reaches halts (.node n l r) regs₀ .halt regs₂ := by
  intro pref k₀ hsub hloc
  rcases ProgramTree.exitTarget_norm_append_false hw pref hsub k₀ hloc with
    ⟨rPC, hrLoc, _, hrTgt⟩
  have h1 := hl (pref ++ [false]) k₀
    (ProgramTree.subtree_append_node root l r n pref hsub).1
    (ProgramTree.locate_subtree_node root l r n pref 0 k₀.val hsub hloc).1 rPC hrTgt
  have h2 := hr (pref ++ [true]) rPC (ProgramTree.subtree_append_node root l r n pref hsub).2 hrLoc
  exact prepend h1 h2

private theorem nodeSeqExit {n : Nat} {inner outer : Exit} {l r : ProgramTree R}
    {regs₀ regs₁ regs₂ : Regs}
    (hw : root.wellFormed = true)
    (join : ∀ {a b c x y z}, reaches a x b y → reaches b y c z → reaches a x c z)
    (inner_live : inner ≠ .halt) (outer_live : outer ≠ .halt)
    (rightTarget : ∀ pref tgt, exitTarget root pref outer = some tgt →
      exitTarget root (pref ++ [true]) inner = some tgt)
    (hl : SubtreeExecution reaches halts l regs₀ .norm regs₁) (hr : SubtreeExecution reaches halts r regs₁ inner regs₂) :
    SubtreeExecution reaches halts (.node n l r) regs₀ outer regs₂ := by
  have targetExecution (exit : Exit) (live : exit ≠ .halt)
      (pref : List Bool) (pc : Fin root.size) (x y : Regs) :
      exitRequirement reaches halts pref pc x exit y =
        (∀ tgt : Fin root.size, exitTarget root pref exit = some tgt → reaches pc x tgt y) := by
    cases exit <;> first | contradiction | rfl
  intro pref k₀ hsub hloc
  rw [targetExecution outer outer_live]
  intro tgt htgt
  rcases ProgramTree.exitTarget_norm_append_false hw pref hsub k₀ hloc with
    ⟨rPC, hrLoc, _, hrTgt⟩
  have h1 := hl (pref ++ [false]) k₀
    (ProgramTree.subtree_append_node root l r n pref hsub).1
    (ProgramTree.locate_subtree_node root l r n pref 0 k₀.val hsub hloc).1 rPC hrTgt
  have h2 := hr (pref ++ [true]) rPC (ProgramTree.subtree_append_node root l r n pref hsub).2 hrLoc
  rw [targetExecution inner inner_live] at h2
  exact join h1 (h2 tgt (rightTarget pref tgt htgt))

theorem nodeSeqNorm {n : Nat} {l r : ProgramTree R}
    {regs₀ regs₁ regs₂ : Regs}
    (hw : root.wellFormed = true)
    (join : ∀ {a b c x y z}, reaches a x b y → reaches b y c z → reaches a x c z)
    (hl : SubtreeExecution reaches halts l regs₀ .norm regs₁) (hr : SubtreeExecution reaches halts r regs₁ .norm regs₂) :
    SubtreeExecution reaches halts (.node n l r) regs₀ .norm regs₂ := by
  refine nodeSeqExit hw join (by intro h; cases h) (by intro h; cases h) ?_ hl hr
  intro pref tgt htgt
  simpa [ProgramTree.exitTarget, ProgramTree.afterPath_append_true] using htgt

theorem nodeSeqBrk {n d : Nat} {l r : ProgramTree R}
    {regs₀ regs₁ regs₂ : Regs}
    (hw : root.wellFormed = true)
    (join : ∀ {a b c x y z}, reaches a x b y → reaches b y c z → reaches a x c z)
    (hd : 0 < d)
    (hl : SubtreeExecution reaches halts l regs₀ .norm regs₁) (hr : SubtreeExecution reaches halts r regs₁ (.brk d) regs₂) :
    SubtreeExecution reaches halts (.node n l r) regs₀ (.brk d) regs₂ := by
  refine nodeSeqExit hw join (by intro h; cases h) (by intro h; cases h) ?_ hl hr
  intro pref tgt htgt
  cases d with
  | zero => omega
  | succ d' => simpa [ProgramTree.exitTarget, ProgramTree.cutPath_append_true_false] using htgt

theorem nodeSeqContEsc {n d : Nat} {l r : ProgramTree R}
    {regs₀ regs₁ regs₂ : Regs}
    (hw : root.wellFormed = true)
    (join : ∀ {a b c x y z}, reaches a x b y → reaches b y c z → reaches a x c z)
    (hl : SubtreeExecution reaches halts l regs₀ .norm regs₁) (hr : SubtreeExecution reaches halts r regs₁ (.cont (d + 2)) regs₂) :
    SubtreeExecution reaches halts (.node n l r) regs₀ (.cont (d + 1)) regs₂ := by
  refine nodeSeqExit hw join (by intro h; cases h) (by intro h; cases h) ?_ hl hr
  intro pref tgt htgt
  simpa [ProgramTree.exitTarget, ProgramTree.cutPath_append_true_succ] using htgt

theorem nodeSeqContLoop {n : Nat} {l r : ProgramTree R}
    {regs₀ regs₁ regs₂ regs₃ : Regs} {ex : ProgramTree.Exit}
    (hw : root.wellFormed = true)
    (join : ∀ {a b c x y z}, reaches a x b y → reaches b y c z → reaches a x c z)
    (prepend : ∀ {a b x y}, reaches a x b y → halts b y → halts a x)
    (hl : SubtreeExecution reaches halts l regs₀ .norm regs₁) (hr : SubtreeExecution reaches halts r regs₁ (.cont 1) regs₂)
    (ih : SubtreeExecution reaches halts (.node n l r) regs₂ ex regs₃) :
    SubtreeExecution reaches halts (.node n l r) regs₀ ex regs₃ := by
  intro pref k₀ hsub hloc
  rcases ProgramTree.exitTarget_norm_append_false hw pref hsub k₀ hloc with
    ⟨rPC, hrLoc, _, hrTgt⟩
  have h1 := hl (pref ++ [false]) k₀
    (ProgramTree.subtree_append_node root l r n pref hsub).1
    (ProgramTree.locate_subtree_node root l r n pref 0 k₀.val hsub hloc).1 rPC hrTgt
  have h2 := hr (pref ++ [true]) rPC
    (ProgramTree.subtree_append_node root l r n pref hsub).2 hrLoc
    k₀ (ProgramTree.exitTarget_cont_one_append_true root pref k₀ hloc)
  have h12 := join h1 h2
  cases ex with
  | halt => exact prepend h12 (ih pref k₀ hsub hloc)
  | norm => intro tgt htgt; exact join h12 (ih pref k₀ hsub hloc tgt htgt)
  | brk _ => intro tgt htgt; exact join h12 (ih pref k₀ hsub hloc tgt htgt)
  | cont _ => intro tgt htgt; exact join h12 (ih pref k₀ hsub hloc tgt htgt)
  | contBrk _ => intro tgt htgt; exact join h12 (ih pref k₀ hsub hloc tgt htgt)

theorem nodeSeqContBrk1 {n : Nat} {l r : ProgramTree R}
    {regs₀ regs₁ regs₂ : Regs}
    (hw : root.wellFormed = true)
    (join : ∀ {a b c x y z}, reaches a x b y → reaches b y c z → reaches a x c z)
    (hl : SubtreeExecution reaches halts l regs₀ .norm regs₁) (hr : SubtreeExecution reaches halts r regs₁ (.contBrk 1) regs₂) :
    SubtreeExecution reaches halts (.node n l r) regs₀ .norm regs₂ := by
  refine nodeSeqExit hw join (by intro h; cases h) (by intro h; cases h) ?_ hl hr
  intro pref tgt htgt
  simpa [ProgramTree.exitTarget, ProgramTree.cutPath_append_true_one] using htgt

theorem nodeSeqContBrkEsc {n d : Nat} {l r : ProgramTree R}
    {regs₀ regs₁ regs₂ : Regs}
    (hw : root.wellFormed = true)
    (join : ∀ {a b c x y z}, reaches a x b y → reaches b y c z → reaches a x c z)
    (hl : SubtreeExecution reaches halts l regs₀ .norm regs₁) (hr : SubtreeExecution reaches halts r regs₁ (.contBrk (d + 2)) regs₂) :
    SubtreeExecution reaches halts (.node n l r) regs₀ (.contBrk (d + 1)) regs₂ := by
  refine nodeSeqExit hw join (by intro h; cases h) (by intro h; cases h) ?_ hl hr
  intro pref tgt htgt
  simpa [ProgramTree.exitTarget, ProgramTree.cutPath_append_true_succ] using htgt

end SubtreeExecution
end OpenTuring.RegisterMachine.ProgramTree
