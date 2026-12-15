module
public import OpenTuring.Theory.ZF.Adapters.ExpandedMembership
public import OpenTuring.SetTheory.Square.FromClassModel
public import OpenTuring.SetTheory.Membership.ZFC

open OpenTuring.Logic.Membership
@[expose] public section

universe u

namespace OpenTuring.Logic.FirstOrder.Expanded

open OpenTuring.SquareRepresentation OpenTuring.SetTheory.Membership

variable {V : Type u} {E G : V → V → Prop}

/-- Expand an ordinary ZFC model by the constantly false relation. -/
theorem zfcExpansion (h : ZFCModel E) :
    ModelWithSchemas (ZFCModel E) E (Binary E (fun _ _ => False)) :=
  ⟨h, h.zf.schemas⟩

end OpenTuring.Logic.FirstOrder.Expanded

namespace OpenTuring.SetTheory.Membership.ModelWithSchemas

open OpenTuring.Logic.FirstOrder OpenTuring.Logic.FirstOrder.Expanded OpenTuring.SquareRepresentation

variable {V : Type u} {E G : V → V → Prop}

/-- The named ZFC adapter adds the model's Choice capability explicitly. -/
noncomputable def contextWithChoice
    (h : ModelWithSchemas (ZFCModel E) E (Binary E G)) (inhabited : Nonempty V) :
    SetContextWithChoice (ClassRelation.algebra E G) V :=
  (squareContext (h.ordinary.zf.operations (fun _ => Classical.choice inhabited)) h.schemas).withChoice (h.ordinary.choice (fun _ => Classical.choice inhabited))

end OpenTuring.SetTheory.Membership.ModelWithSchemas
