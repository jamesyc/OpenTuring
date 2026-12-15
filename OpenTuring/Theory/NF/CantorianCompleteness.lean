module
public import OpenTuring.Theory.NF.CantorianSets
public import OpenTuring.Theory.NF.Completeness

/-! The optional NF+CS theory reuses generic Henkin completeness. This module
is kept separate so pure NF developments need not import the CS extension.
-/
@[expose] public section

namespace OpenTuring.Theory.NF
open OpenTuring.Logic.Membership

/-- Consistency of the explicit NF+CS theory yields a countable model of its
exact semantic interface. This is a metatheoretic theorem, not internal PA
reflection or a primitive-recursive refutation transformation. -/
theorem countable_csModel_of_consistent (consistent : Theory.Consistent withCS) :
    ∃ (V : Type) (E : V → V → Prop), Nonempty (OpenTuring.Logic.FirstOrder.Expanded.Listing V) ∧ CSModel E := by
  obtain ⟨V,E,listing,valid⟩ := Theory.countable_model_of_consistency withCS consistent
    (fun _ => withCS_closed) withCS_equalityDerivations
  obtain ⟨enumeration⟩ := listing
  exact ⟨V,E,⟨enumeration⟩,csModel_iff_assignmentValid.mpr ⟨⟨enumeration.get 0⟩,valid⟩⟩

theorem withCS_consistent_iff_model : Theory.Consistent withCS ↔
    ∃ (V : Type) (E : V → V → Prop), CSModel E := by
  constructor
  · intro consistent
    obtain ⟨V,E,_,model⟩ := countable_csModel_of_consistent consistent
    exact ⟨V,E,model⟩
  · rintro ⟨V,E,model⟩
    exact model.consistent

/-- Completeness for the optional NF+CS theory, via the exact model interface. -/
theorem withCS_complete {p : Formula} (closed : Closed p)
    (valid : ∀ (V : Type) (E : V → V → Prop), CSModel E →
      ∀ env : Nat → V, eval E p env) : Theory.Derives withCS p :=
  Theory.complete withCS (fun _ => withCS_closed) withCS_equalityDerivations closed
    (fun V E inhabited axioms => valid V E (csModel_iff_assignmentValid.mpr ⟨inhabited,axioms⟩))

end OpenTuring.Theory.NF
