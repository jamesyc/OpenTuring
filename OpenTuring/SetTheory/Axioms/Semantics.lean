module
public import OpenTuring.SetTheory.Axioms
public import OpenTuring.Logic.Membership.Soundness

open OpenTuring.Logic.Membership

@[expose] public section

namespace OpenTuring.SetTheory.Axioms

/-- Semantic formulation of the two schemas at an arbitrary assignment
of their finite parameter list. -/
theorem eval_separation {Point : Type u} {E : Point → Point → Prop} (p : Formula) (s : Nat → Point) :
    eval E (separationFormula (rename sepIndex p)) s ↔
    ∀ a, ∃ b, ∀ x, E x b ↔ E x a ∧ eval E p (pushValue s x) := by
  have renameAt (a b x : Point) :
      (pushValue (pushValue (pushValue s a) b) x) ∘ sepIndex = pushValue s x := by
    funext i
    cases i <;> rfl
  simp only [separationFormula, sourceIff, eval, OpenTuring.Logic.Membership.eval_rename, renameAt, pushValue, iff_def]

theorem eval_replacement {Point : Type u} {E : Point → Point → Prop} (p : Formula) (s : Nat → Point) :
    eval E (replacementFormula (rename repAIndex p) (rename repBIndex p) (rename repCIndex p)) s ↔
    (let R := fun x y => eval E p (pushValue (pushValue s y) x)
     (∀ x y z, R x y → R x z → y = z) → ∀ a, ∃ b, ∀ y, E y b ↔ ∃ x, E x a ∧ R x y) := by
  have renameA (x y z : Point) :
      (pushValue (pushValue (pushValue s x) y) z) ∘ repAIndex = pushValue (pushValue s y) x := by
    funext i
    cases i with
    | zero => rfl
    | succ i => cases i <;> rfl
  have renameB (x y z : Point) :
      (pushValue (pushValue (pushValue s x) y) z) ∘ repBIndex = pushValue (pushValue s z) x := by
    funext i
    cases i with
    | zero => rfl
    | succ i => cases i <;> rfl
  have renameC (a b y x : Point) :
      (pushValue (pushValue (pushValue (pushValue s a) b) y) x) ∘ repCIndex =
        pushValue (pushValue s y) x := by
    funext i
    cases i with
    | zero => rfl
    | succ i => cases i <;> rfl
  simp only [replacementFormula, functionalityFormula, sourceIff, eval, OpenTuring.Logic.Membership.eval_rename,
    renameA, renameB, renameC, pushValue, iff_def]

end OpenTuring.SetTheory.Axioms
