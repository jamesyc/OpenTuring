module
public import OpenTuring.SetTheory.Order.FiniteInduction
public import OpenTuring.SetTheory.FiniteSets

/-! The injection and adjunction definitions of internal finiteness
coincide.  The bridge reuses the existing finite image and powerset proofs. -/
@[expose] public section

namespace OpenTuring.SetTheory.Order

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem internallyFinite_iff_finiteSet (A : V) :
    InternallyFinite A ↔ OpenTuring.SetTheory.FiniteSets.FiniteSet A := by
  constructor
  · intro finite
    apply finite.induction OpenTuring.SetTheory.FiniteSets.finite_defined
      OpenTuring.SetTheory.FiniteSets.FiniteSet.zero
    exact fun _ _ previous x => previous.insert x
  · intro finite
    apply OpenTuring.SetTheory.FiniteSets.induction finite InternallyFinite internallyFinite_defined
      InternallyFinite.empty
    exact fun _ _ previous x _ => previous.insert x

namespace InternallyFinite

theorem image {A : V} (finite : InternallyFinite A) (f : V → V)
    (defined : ℒₛₑₜ-function₁[V] f) : InternallyFinite (repl f defined A) :=
  (internallyFinite_iff_finiteSet _).mpr (((internallyFinite_iff_finiteSet A).mp finite).image f defined)

theorem power {A : V} (finite : InternallyFinite A) : InternallyFinite (℘ A) :=
  (internallyFinite_iff_finiteSet _).mpr (((internallyFinite_iff_finiteSet A).mp finite).power)

theorem range {sequence : V} (seq : Seq sequence) (short : lh sequence ∈ (ω : V)) :
    InternallyFinite (SetTheory.range sequence) :=
  (internallyFinite_iff_finiteSet _).mpr (OpenTuring.SetTheory.FiniteSets.finite_range seq short)

end InternallyFinite
end OpenTuring.SetTheory.Order
