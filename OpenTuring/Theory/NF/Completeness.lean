module
public import OpenTuring.Theory.NF.Semantics
public import OpenTuring.Logic.Completeness

/-! Pure NF uses the existing membership-calculus Henkin construction.
This is an external model-existence and completeness theorem; it asserts no
arithmetized proof translation or internal reflection principle.
-/
@[expose] public section

namespace OpenTuring.Theory.NF
open OpenTuring.Logic.Membership

/-- A consistent pure NF theory has a countable relation model. -/
theorem countable_model_of_consistent (consistent : Consistent) :
    ∃ (V : Type) (E : V → V → Prop), Nonempty (OpenTuring.Logic.FirstOrder.Expanded.Listing V) ∧ SetModel E := by
  obtain ⟨V,E,listing,valid⟩ := Theory.countable_model_of_consistency Axiom consistent
    (fun _ => axiom_closed) equalityDerivations
  obtain ⟨enumeration⟩ := listing
  exact ⟨V,E,⟨enumeration⟩,SetModel.of_assignmentValid ⟨enumeration.get 0⟩ valid⟩

theorem consistent_iff_model : Consistent ↔ ∃ (V : Type) (E : V → V → Prop), SetModel E := by
  constructor
  · intro consistent
    obtain ⟨V,E,_,model⟩ := countable_model_of_consistent consistent
    exact ⟨V,E,model⟩
  · rintro ⟨V,E,model⟩
    exact model.consistent

/-- Semantic consequences over the exact pure NF interface are derivable. -/
theorem complete {p : Formula} (closed : Closed p)
    (valid : ∀ (V : Type) (E : V → V → Prop), SetModel E →
      ∀ env : Nat → V, eval E p env) : Provable p :=
  Theory.complete Axiom (fun _ => axiom_closed) equalityDerivations closed
    (fun V E inhabited axioms => valid V E (SetModel.of_assignmentValid inhabited axioms))

end OpenTuring.Theory.NF
