module
public import OpenTuring.Theory.NFU.Foundation.PartitionSyntax
public import OpenTuring.Theory.NFU.Partition
public import OpenTuring.Theory.NFU.FoundationZF

/-! Calibration of the single source partition formula at every internal
fixed-domain argument. This is uniform in the source model and in its
possibly nonstandard natural indices. The existing class-code surjection
accounts for the class quantifiers. -/
@[expose] public section
namespace OpenTuring.Theory.NFU.Foundation.PartitionSyntax
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Membership
open GraphSyntax

variable {V : Type} [Nonempty V] [ambient : Tarski.Structure language V]
variable [Tarski.Structure.Eq language V]
variable (model : NFU.SetModel (setPredicate ambient) (membership ambient))
variable (cs : OpenTuring.SetTheory.Cantorian.Axiom (membership ambient))
variable (infinity : AdjunctionInfinity (membership ambient))

omit [Tarski.Structure.Eq language V] in
theorem forall_fixed_iff (P : V → Prop) :
    (∀ x, model.GraphFixed x → P x) ↔ ∀ x : model.FixedPoint, P x.val :=
  ⟨fun all x => all x.val x.property, fun all x fixed => all ⟨x,fixed⟩⟩

omit [Tarski.Structure.Eq language V] in
theorem exists_fixed_iff (P : V → Prop) :
    (∃ x, model.GraphFixed x ∧ P x) ↔ ∃ x : model.FixedPoint, P x.val :=
  ⟨fun ⟨x,fixed,holds⟩ => ⟨⟨x,fixed⟩,holds⟩, fun ⟨x,holds⟩ => ⟨x.val,x.property,holds⟩⟩

omit [Tarski.Structure.Eq language V] in
theorem fixed_value_eq (x y : model.FixedPoint) : x.val = y.val ↔ x = y :=
  ⟨Subtype.ext, fun same => congrArg Subtype.val same⟩

include infinity in
theorem ordinal_value (x : model.FixedPoint) :
    ordinalDef.Evalb ![x.val] ↔ Ordinal (model.fixedSquareContext cs).mem x := by
  let : model.FixedPoint↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := model.fixed_foundationZF cs infinity
  have reading := (fixed_translate_one model IsOrdinal.dfn x).trans
    ((IsOrdinal.defined.iff ![x]).trans
    ⟨(model.fixedSquareContext cs).internal_ordinal_of_foundation (fun _ _ => Iff.rfl),
      (model.fixedSquareContext cs).foundation_ordinal_of_internal (fun _ _ => Iff.rfl)⟩)
  simpa [ordinalDef, Function.comp_def] using reading

include infinity in
theorem orderType_value (sample n : model.FixedPoint) :
    orderTypeDef.Evalb ![sample.val,n.val] ↔
      (model.fixedSquareContext cs).OrderType (model.fixedSquareContext cs).mem sample n := by
  let : model.FixedPoint↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := model.fixed_foundationZF cs infinity
  have reading := (fixed_translate_two model OpenTuring.SetTheory.Order.membershipOrderTypeDef
    sample n).trans
    (((model.fixedSquareContext cs).membershipOrderType_defines (fun _ _ => Iff.rfl)).iff ![sample,n])
  simpa [orderTypeDef, Function.comp_def] using reading

theorem relation_value (code : V) (x y : model.FixedPoint) :
    rawRelationDef.Evalb ![code,x.val,y.val] ↔
      (model.fixedSquareContext cs).square.rel (model.fixedRelationOfCode code) x y :=
  (rawRelation_defines model).iff ![code,x.val,y.val]

theorem membership_value (x y : model.FixedPoint) :
    graphMembershipDef.Evalb ![x.val,y.val] ↔ (model.fixedSquareContext cs).mem x y :=
  (graphMembership_defines model).iff ![x.val,y.val]

include infinity in
theorem ordinalSample_value (e : V) (n sample : model.FixedPoint) :
    ordinalSampleDef.Evalb ![e,n.val,sample.val] ↔
      (model.fixedSquareContext cs).OrdinalSample (model.fixedRelationOfCode e) n sample := by
  simp [ordinalSampleDef, graphFixed_defines model |>.iff, forall_fixed_iff model,
    ordinal_value model cs infinity, orderType_value model cs infinity,
    relation_value model cs, membership_value model cs,
    OpenTuring.SquareRepresentation.SquareContext.OrdinalSample,
    OpenTuring.SquareRepresentation.SquareContext.OrdinalMembers]

include infinity in
theorem unbounded_value (e : V) :
    unboundedDef.Evalb ![e] ↔
      (model.fixedSquareContext cs).UnboundedOrdinalClass (model.fixedRelationOfCode e) := by
  simp [unboundedDef, graphFixed_defines model |>.iff, forall_fixed_iff model,
    exists_fixed_iff model, ordinal_value model cs infinity,
    relation_value model cs, membership_value model cs,
    OpenTuring.SquareRepresentation.SquareContext.UnboundedOrdinalClass]

include infinity in
theorem colouring_value (e f : V) (n palette : model.FixedPoint) :
    colouringDef.Evalb ![e,f,n.val,palette.val] ↔
      (model.fixedSquareContext cs).ClassColouring
        (model.fixedRelationOfCode e) (model.fixedRelationOfCode f) n palette := by
  simp [colouringDef, graphFixed_defines model |>.iff, forall_fixed_iff model,
    exists_fixed_iff model, ordinalSample_value model cs infinity,
    relation_value model cs, membership_value model cs, fixed_value_eq model,
    OpenTuring.SquareRepresentation.SquareContext.ClassColouring]

include infinity in
theorem homogeneous_value (h f : V) (n colour : model.FixedPoint) :
    homogeneousDef.Evalb ![h,f,n.val,colour.val] ↔
      (model.fixedSquareContext cs).Homogeneous
        (model.fixedRelationOfCode h) (model.fixedRelationOfCode f) n colour := by
  simp [homogeneousDef, graphFixed_defines model |>.iff, forall_fixed_iff model,
    ordinalSample_value model cs infinity, relation_value model cs,
    OpenTuring.SquareRepresentation.SquareContext.Homogeneous]

include infinity in
theorem partition_value (n : model.FixedPoint) :
    partitionDef.Evalb ![n.val] ↔ (model.fixedSquareContext cs).PartitionProperty n := by
  simp only [OpenTuring.SquareRepresentation.SquareContext.PartitionProperty,
    model.forall_fixedRelation_iff_core, model.exists_fixedRelation_iff_core]
  simp [partitionDef, graphFixed_defines model |>.iff, forall_fixed_iff model,
    exists_fixed_iff model, unbounded_value model cs infinity,
    colouring_value model cs infinity, homogeneous_value model cs infinity,
    relation_value model cs, membership_value model cs]

end OpenTuring.Theory.NFU.Foundation.PartitionSyntax
