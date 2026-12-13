module
public import Berkeley_279.Source.Data
public import OpenTuring.SetTheory.Graphs.GoodImages
public import OpenTuring.SetTheory.GateModel.FiniteAxioms

open OpenTuring.Graph (TotalStrongMultimap)

/-!
# Semantic meaning of the four actual emitted primitive formulas

This file connects the literal primitive ASTs from `Source.Data` to the
displayed membership formulas.  These are logical normalization results:
they use no set-theoretic axioms and keep the native `E` relation explicit.
-/

@[expose] public section
namespace Berkeley_279.SetTheory
open OpenTuring.SetTheory.Graph OpenTuring.GateModel.Direct
open Berkeley_279.Source

universe u
variable {α : Type u}

private def nativeNegRelation (S x y : Nat) : Formula :=
  .Q 7 (.Q 8 (.I
    (.I (.I (.I (.I (.I (.I (.N 8 0) (.N y 8)) .F) (.N 7 S)) .F)
      (.N 8 7)) .F) (.N x 7)))

private theorem eval_nativeNegRelation (mem nativeE : α → α → Prop)
    (s : Nat → α) (S x y : Nat)
    (hS7 : S ≠ 7) (hS8 : S ≠ 8)
    (hx7 : x ≠ 7) (hx8 : x ≠ 8)
    (hy7 : y ≠ 7) (hy8 : y ≠ 8) :
    (nativeNegRelation S x y).eval mem nativeE s ↔
      ¬Decoded mem (s 0) (s S) (s x) (s y) := by
  classical
  simp [nativeNegRelation, Formula.eval, OpenTuring.Store.set,
    hS7, hS8, hx7, hx8, hy7, hy8, Decoded,
    not_imp, and_comm, and_left_comm]
  constructor
  · intro h p t htp hpS hxp hyt
    apply Classical.byContradiction
    intro htG
    exact h p t htp hpS hyt htG hxp
  · intro h p t htp hpS hyt htG hxp
    exact htG (h p t htp hpS hxp hyt)

private def factoredAxiom4 : Formula :=
  (.I (.Q 1 (.I (.Q 0 (.I (.Q 4 (.I
    (.Q 1 (.I (.Q 3 (.I (.I (.I
      (.Q 2 (.I (.I (.N 2 0) .F)
        (.Q 5 (.I (.I (nativeNegRelation 4 5 2) .F)
          (.I (nativeNegRelation 0 3 2) (nativeNegRelation 0 1 5))))))
      (nativeNegRelation 4 1 3)) .F) (.N 3 0))) (.N 1 0)))
    (.Q 3 (.I (nativeNegRelation 4 3 3) (.N 3 1))))) .F)) .F)) .F)

private theorem axiom4_eq_factored : axiom4 = factoredAxiom4 := rfl

theorem eval_axiom1 (mem nativeE : α → α → Prop) (s : Nat → α) :
    axiom1.eval mem nativeE s ↔
      ((∀ z, mem z (s 1) ↔ mem z (s 0)) → ¬nativeE (s 1) (s 0)) := by
  classical
  simp [axiom1, Formula.eval, OpenTuring.Store.set, not_imp,
    Decidable.not_imp_not, iff_iff_implies_and_implies]

theorem eval_axiom2 (mem nativeE : α → α → Prop) (s : Nat → α) :
    axiom2.eval mem nativeE s ↔
      (mem (s 1) (s 0) → HasMinimalMember mem (s 0)) := by
  classical
  simp [axiom2, Formula.eval, OpenTuring.Store.set, HasMinimalMember,
    Decidable.imp_iff_not_or, or_comm]

theorem eval_axiom3 (mem nativeE : α → α → Prop) (s : Nat → α) :
    axiom3.eval mem nativeE s ↔
      ∃ S, ∀ x, mem x S ↔ mem x (s 0) ∧ mem x (s 2) := by
  classical
  simp [axiom3, Formula.eval, OpenTuring.Store.set, iff_iff_implies_and_implies,
    Decidable.imp_iff_not_or, and_comm, or_comm]

theorem eval_axiom4 (mem nativeE : α → α → Prop) (s : Nat → α) :
    axiom4.eval mem nativeE s ↔ GraphSentenceMeaning mem := by
  classical
  rw [axiom4_eq_factored]
  simp [factoredAxiom4, Formula.eval, eval_nativeNegRelation, OpenTuring.Store.set,
    GraphSentenceMeaning, Decidable.imp_iff_not_or,
    and_comm, or_comm, or_assoc]

/-- The literal primitive axiom and the displayed closed first-order formula
have identical truth values, even under different variable assignments. -/
theorem eval_axiom4_iff_displayed (mem nativeE : α → α → Prop)
    (s t : Nat → α) :
    axiom4.eval mem nativeE s ↔
      OpenTuring.Logic.Membership.eval mem graphSentence t :=
  (eval_axiom4 mem nativeE s).trans (eval_graphSentence mem t).symm

/-- The exact emitted fourth axiom, rather than an assumed substitute, gives
the previously proved multivalued relation.  This is still a predicate-level
result, not the unformalized equivalence with Berkeley-cardinal existence. -/
theorem emitted_axiom4_has_multimap (mem nativeE : α → α → Prop)
    (s : Nat → α) (h : axiom4.eval mem nativeE s) :
    ∃ a, ∀ G, ∃ R : α → α → Prop,
      TotalStrongMultimap (fun x => mem x G) (Decoded mem G G) R ∧
        ∃ z, mem z a ∧ ¬R z z :=
  graphSentenceMeaning_has_multimap mem ((eval_axiom4 mem nativeE s).mp h)

end Berkeley_279.SetTheory
