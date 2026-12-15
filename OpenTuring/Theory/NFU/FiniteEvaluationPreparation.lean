module
public import OpenTuring.Theory.NFU.Preparation
public import OpenTuring.SetTheory.Classes.ConstructibleLadder
public import OpenTuring.SetTheory.Classes.TransitiveClassBounds
public import OpenTuring.Theory.NF.FiniteAxioms.Evaluation.SupportedColorings
public import OpenTuring.Theory.NF.FiniteAxioms.FiniteSatisfaction.TransitiveClass
public import OpenTuring.SetTheory.Omega.Constructible

/-! Preparation for the actual finite evaluation in the constructible
inner universe of an NFU fixed-point model. The admission class and both
coloring graphs are constructed here. The cutoff ranges over the entire
inner omega, which is identified with the entire fixed-point omega.
No satisfaction or finite-bank claim is a field of the preparation. -/
@[expose] public section
namespace OpenTuring.Theory.NFU.SetModel
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Classes OpenTuring.SetTheory.Order
open OpenTuring.Theory.NF.FiniteAxioms
open OpenTuring.OmegaInterpretation (arithmeticTranslation)
open scoped FFL.FirstOrder.Arithmetic

variable {V : Type} {S : V → Prop} {E : V → V → Prop} [Nonempty V]
variable (model : SetModel S E) (cs : OpenTuring.SetTheory.Cantorian.Axiom E)
variable (infinity : OpenTuring.SetTheory.Membership.AdjunctionInfinity E)

local notation "Host" => ConstructiblePoint (∅ : model.FixedPoint)
local notation "N" => arithmeticTranslation.Model Host
attribute [local irreducible] arithmeticTranslation

theorem fixed_evaluation_height :
    letI := model.fixed_foundationZF cs infinity
    letI : Host↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := class_zf (∅ : model.FixedPoint)
    ∀ cutoff : N, (model.fixedSquareContext cs).succ (10*cutoff+15).val.val =
      (10*OpenTuring.OmegaInterpretation.constructibleNumbers cutoff+16).val := by
  let := model.fixed_foundationZF cs infinity
  let : Host↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := class_zf (∅ : model.FixedPoint)
  intro cutoff
  let context := model.fixedSquareContext cs
  have successor (point : model.FixedPoint) : context.succ point = SetTheory.succ point := by
    apply mem_ext_iff.mpr
    intro element
    change context.mem element (context.succ point) ↔ element ∈ SetTheory.succ point
    rw [context.mem_succ,mem_succ_iff]
    exact or_comm
  let inclusion := OpenTuring.OmegaInterpretation.constructibleInclusion (X := (∅ : model.FixedPoint))
  have plusOne : (15 : N)+1 = 16 := by norm_num
  calc
    context.succ (10*cutoff+15).val.val = SetTheory.succ (10*cutoff+15).val.val := successor _
    _ = (SetTheory.succ (10*cutoff+15).val).val := (TransitiveClass.succ_val _).symm
    _ = ((10*cutoff+15)+1).val.val := congrArg Subtype.val (OpenTuring.OmegaInterpretation.val_add_one _).symm
    _ = (10*cutoff+16).val.val := by rw [add_assoc,plusOne]
    _ = (inclusion.numbers (10*cutoff+16)).val := (inclusion.numbers_val _).symm
    _ = (10*OpenTuring.OmegaInterpretation.constructibleNumbers cutoff+16).val := by
      exact congrArg OpenTuring.FirstOrder.DirectTranslation.Model.val (inclusion.numbers_affine 10 16 cutoff)

theorem fixed_evaluation_cutoff :
    letI := model.fixed_foundationZF cs infinity
    letI : Host↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := class_zf (∅ : model.FixedPoint)
    ∀ cutoff : arithmeticTranslation.Model model.FixedPoint, ∃ inner : N,
      inner.val.val = cutoff.val ∧
      (model.fixedSquareContext cs).succ (10*inner+15).val.val = (10*cutoff+16).val := by
  let := model.fixed_foundationZF cs infinity
  let : Host↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := class_zf (∅ : model.FixedPoint)
  intro cutoff
  let inclusion := OpenTuring.OmegaInterpretation.constructibleInclusion (X := (∅ : model.FixedPoint))
  let inner := inclusion.numbers.symm cutoff
  have roundtrip : inclusion.numbers inner = cutoff := inclusion.numbers.apply_symm_apply cutoff
  refine ⟨inner,?_,?_⟩
  · exact (inclusion.numbers_val inner).symm.trans
      (congrArg OpenTuring.FirstOrder.DirectTranslation.Model.val roundtrip)
  · rw [fixed_evaluation_height model cs infinity]
    change (10*inclusion.numbers inner+16).val = (10*cutoff+16).val
    rw [roundtrip]

theorem fixed_finite_evaluation_preparation :
    letI := model.fixed_foundationZF cs infinity
    letI : Host↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := class_zf (∅ : model.FixedPoint)
    ∀ cutoff : N, (model.fixedSquareContext cs).PartitionProperty
      ((model.fixedSquareContext cs).succ (10*cutoff+15).val.val) →
    ∃ admission host : model.FixedRelation,
      (∀ level entry : Host, (model.fixedSquareContext cs).square.rel admission level.val entry.val ↔
        entry ∈ CanonicalAdmission.bound (constructibleLadder (V := model.FixedPoint)) cutoff.val level) ∧
      (∀ point, (model.fixedSquareContext cs).square.rel host point point ↔
        RelativeConstructible (∅ : model.FixedPoint) point) ∧
      ∃ top : Ordinal Host, (top : Host) ≠ ∅ ∧
        (model.fixedSquareContext cs).GoodPreparation host admission (ω : model.FixedPoint)
          (10*cutoff+15).val.val (Evaluation.MarkerColors.firstPalette cutoff.val).val top.val.val
          (Evaluation.SupportedAlgebra.firstGraph (constructibleLadder (V := model.FixedPoint)) top
            (℘ (top : Host)) (10*cutoff+15).val cutoff.val (5*cutoff+6).val).val
          (Evaluation.SupportedAlgebra.secondGraph (constructibleLadder (V := model.FixedPoint)) top
            (℘ (top : Host)) (10*cutoff+15).val cutoff.val (5*cutoff+6).val).val := by
  let := model.fixed_foundationZF cs infinity
  let : Host↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := class_zf (∅ : model.FixedPoint)
  intro cutoff partition
  let context := model.fixedSquareContext cs
  let ladder := constructibleLadder (V := model.FixedPoint)
  obtain ⟨admission,admissionReading,_,bounded⟩ := context.transitiveClass_boundedRelation
    (fun _ _ => Iff.rfl) (model.fixed_classComprehension cs)
    (CanonicalAdmission.bound ladder cutoff.val) (CanonicalAdmission.bound_level_defined ladder cutoff.val)
  obtain ⟨host,delta,hostReading,deltaOrdinal,deltaNonzero,prepares⟩ :=
    model.fixed_constructible_preparation cs infinity
      (q := admission) (palette := (Evaluation.MarkerColors.firstPalette cutoff.val).val)
      partition (fun point _ => bounded point)
  have deltaTyped : IsOrdinal delta := context.foundation_ordinal_of_internal (fun _ _ => Iff.rfl) deltaOrdinal
  let innerDelta : Host := ⟨delta,ordinal_in_class (∅ : model.FixedPoint) deltaTyped.toOrdinal⟩
  let top : Ordinal Host := ⟨innerDelta,(TransitiveClass.ordinal_iff innerDelta).mpr deltaTyped⟩
  have nonzero : (top : Host) ≠ ∅ := by
    intro same
    apply deltaNonzero
    calc
      delta = (∅ : Host).val := congrArg Subtype.val same
      _ = (∅ : model.FixedPoint) := TransitiveClass.empty_val
      _ = context.empty := (context.foundation_empty_eq (fun _ _ => Iff.rfl)).symm
  let first := Evaluation.SupportedAlgebra.firstGraph ladder top
    (℘ (top : Host)) (10*cutoff+15).val cutoff.val (5*cutoff+6).val
  let second := Evaluation.SupportedAlgebra.secondGraph ladder top
    (℘ (top : Host)) (10*cutoff+15).val cutoff.val (5*cutoff+6).val
  have firstFunction : context.GraphFunction first.val :=
    context.transitiveClass_graphFunction (fun _ _ => Iff.rfl)
      (IsFunction.of_mem (Evaluation.SupportedAlgebra.firstGraph_function ladder top _ _ _ _))
  have secondFunction : context.GraphFunction second.val :=
    context.transitiveClass_graphFunction (fun _ _ => Iff.rfl)
      (Evaluation.SupportedAlgebra.secondGraph_isFunction ladder top _ _ _ _)
  exact ⟨admission,host,admissionReading,hostReading,top,nonzero,
    prepares first.val second.val first.property firstFunction second.property secondFunction⟩

theorem fixed_satisfaction_of_inner :
    letI := model.fixed_foundationZF cs infinity
    letI : Host↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := class_zf (∅ : model.FixedPoint)
    ∀ truth cutoff : Host, FiniteSatisfaction.Satisfied truth cutoff →
      FiniteSatisfaction.Satisfied truth.val cutoff.val := by
  let := model.fixed_foundationZF cs infinity
  let : Host↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := class_zf (∅ : model.FixedPoint)
  intro truth cutoff satisfied
  exact (FiniteSatisfaction.satisfied_transitiveClass_iff truth cutoff).mp satisfied

end OpenTuring.Theory.NFU.SetModel
