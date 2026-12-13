module
public import OpenTuring.Arithmetic.OmegaContext

/-! Choose an internal omega and its carrier independently of arithmetic operations. -/
@[expose] public section
namespace OpenTuring.Logic.FirstOrder.Expanded

variable {V : Type u} {E G : V → V → Prop} {base : Prop} [GuardedArithmeticBase E base]

/-- An internal omega object. Merely choosing its carrier does not require full
schemas. Import OmegaStructure for operations with full-language schemas. -/
structure OmegaDomain {S R : (V → V → Prop) → Prop}
    (L : OpenTuring.SetTheory.Membership.ModelWithSchemas base E S R) (inhabited : Nonempty V) where
  omega : V
  specification : OpenTuring.SetTheory.Arithmetic.Omega E omega

namespace OmegaDomain

/-- Construct the natural-number domain from the base's supplied existence capability. -/
noncomputable def ofModel {S R : (V → V → Prop) → Prop}
    (L : OpenTuring.SetTheory.Membership.ModelWithSchemas base E S R) (inhabited : Nonempty V) :
    OmegaDomain L inhabited :=
  let omega := GuardedArithmeticBase.omega_exists L.ordinary inhabited
  ⟨Classical.choose omega, Classical.choose_spec omega⟩

/-- The carrier depends on the chosen omega, independently of admitted schemas. -/
def Points {S R : (V → V → Prop) → Prop} {L : OpenTuring.SetTheory.Membership.ModelWithSchemas base E S R}
    {inhabited : Nonempty V} (D : OmegaDomain L inhabited) := {x : V // E x D.omega}

/-- Keep the same omega object when supplying the full schemas needed for the
existing arithmetic construction. -/
def withFullSchemas {S R : (V → V → Prop) → Prop} {L : OpenTuring.SetTheory.Membership.ModelWithSchemas base E S R}
    {inhabited : Nonempty V} (D : OmegaDomain L inhabited)
    (separationIncluded : ∀ r, Binary E G r → S r)
    (replacementIncluded : ∀ r, Binary E G r → R r) :
    OmegaDomain (GuardedArithmeticModel.fullSchemas (G := G) L
      separationIncluded replacementIncluded) inhabited :=
  ⟨D.omega, D.specification⟩

end OmegaDomain
end OpenTuring.Logic.FirstOrder.Expanded
