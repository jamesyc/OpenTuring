module
public import OpenTuring.Theory.NF.FiniteAxioms.Evaluation.EvaluatedRigidity
public import OpenTuring.Theory.NF.FiniteAxioms.Evaluation.CantorianFlagTransport
public import OpenTuring.Theory.NF.FiniteAxioms.Evaluation.SupportedPlacementWindows

/-! A common bounded truth set supplies every concrete flag in an
internally finite rigidity descent. Window availability is derived from
the increasing placement and explicit endpoint inequalities. -/
@[expose] public section
namespace OpenTuring.Theory.NF.FiniteAxioms.Evaluation.ReversedEvaluations
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.Actions
open OpenTuring.SetTheory.Supported OpenTuring.SetTheory.Supported.Tower
open OpenTuring.SetTheory.Recursion
open OpenTuring.OmegaInterpretation (arithmeticTranslation model_mem_omega lt_iff_mem)
open OpenTuring.Encoding.Pairing.Square
open SupportedWindow
open scoped FFL.FirstOrder.Arithmetic

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
local notation "N" => arithmeticTranslation.Model V
attribute [local irreducible] arithmeticTranslation
variable {order : DefinableGlobalWellOrder V} (ladder : ClosedLadder order) (top : Ordinal V)

theorem reversed_window_data {length lower upper origin last : N} {sample placement : V}
    (enumeration : OrdinalSample.Enumerates length.val sample placement)
    (bounded : ∀ stage ∈ sample, stage ∈ succ (top : V)) (proper : ∀ stage ∈ sample, stage ≠ 0)
    (space : 5+(last+3) ≤ origin+4) (padding : origin+8 < length)
    (truthStart : lower+last ≤ origin+4) (truthEnd : origin+4 ≤ upper)
    {index : N} (inside : index < last) :
    Window top placement ((origin+4)-(index+4)) ∧
      lower ≤ position ((origin+4)-(index+4)) 4 ∧ position ((origin+4)-(index+4)) 4 ≤ upper := by
  have indexBound : index+4 ≤ last+3 := by
    have incremented := NaturalWindows.add_on_right (Arithmetic.succ_le_iff_lt.mpr inside) 3
    simpa only [add_assoc,show (1 : N)+3=4 by norm_num] using incremented
  have room : index+4 ≤ origin+4 := indexBound.trans ((by simp : last+3 ≤ 5+(last+3)).trans space)
  have center : position ((origin+4)-(index+4)) 4 = (origin+4)-index := by
    have identity := sub_local_offset (origin+4) index room (by decide : 0 ≤ 4)
    simp only [Nat.cast_zero,add_zero,Nat.sub_zero,Nat.cast_ofNat] at identity
    simpa only [position,Nat.cast_ofNat] using identity.symm
  have centerUpper : position ((origin+4)-(index+4)) 4 ≤ origin+4 := by rw [center]; simp
  have windowSpace : 5 ≤ (origin+4)-(index+4) := by
    apply le_tsub_of_add_le_right
    exact (NaturalWindows.add_on_left indexBound 5).trans space
  have endpoint : ((origin+4)-(index+4))+8 < length := by
    have plus := NaturalWindows.add_on_right centerUpper 4
    have regroup : ((origin+4)-(index+4))+8 = position ((origin+4)-(index+4)) 4+4 := by
      simp only [position,Nat.cast_ofNat,add_assoc,show (4 : N)+4=8 by norm_num]
    rw [regroup]
    exact plus.trans_lt (by simpa only [add_assoc,show (4 : N)+4=8 by norm_num] using padding)
  refine ⟨window_of_enumeration enumeration windowSpace endpoint bounded proper,?_,centerUpper.trans truthEnd⟩
  rw [center]
  apply le_tsub_of_add_le_right
  exact (NaturalWindows.add_on_left inside.le lower).trans truthStart

theorem rigid_of_common_truth {length cutoff lower upper base origin last : N} {sample placement : V} {truth : N → Prop}
    (enumeration : OrdinalSample.Enumerates length.val sample placement)
    (bounded : ∀ stage ∈ sample, stage ∈ succ (top : V)) (proper : ∀ stage ∈ sample, stage ≠ 0)
    (reference : Window top placement base)
    (common : WindowTruth (SupportedAlgebra.algebra ladder top) (SupportedAlgebra.membership ladder top)
      placement cutoff lower upper truth)
    (after : lower ≤ position base 4) (before : position base 4 ≤ upper)
    (space : 5+(last+3) ≤ origin+4) (padding : origin+8 < length)
    (truthStart : lower+last ≤ origin+4) (truthEnd : origin+4 ≤ upper)
    (graph object : N)
    (flagBounds : ∀ tag : Fin 3, Tags.evenCode graph
      (Numerical.binaryValue (OperationTag.flag tag) graph (frameCode object)) < cutoff)
    (flags : ∀ tag, CantorianSelectors.Context.condition ladder top tag (flagContext ladder top placement base graph object))
    (absent : znth placement ((origin+4)-(last+2)).val ∉
      MarkerColors.badPaths ladder top (SupportedAlgebra.algebra ladder top) placement object.val (origin+2).val) :
    let context := MarkerColors.frameContext (SupportedAlgebra.algebra ladder top) placement object.val (origin+2).val
    FourLevelFrame.Valid ladder top context ∧
      (∀ member ∈ FourLevelFrame.members ladder top context,
        Supports (automorphisms (pool ladder top) (books ladder top) (FourLevelFrame.height context))
          (fun moving => FourLevelFrame.memberAction ladder top context moving member = member)
          (FourLevelFrame.base ladder top context)) ∧
      FourLevelFrame.members ladder top context ≤# ladder.level (succ (FourLevelFrame.height context)) := by
  have data (index : N) (inside : index < last) :=
    reversed_window_data top enumeration bounded proper space padding truthStart truthEnd (index := index) inside
  have peakBound : origin+4 < length :=
    (NaturalWindows.add_on_left (by norm_num : (4 : N) ≤ 8) origin).trans_lt padding
  exact evaluated_rigid_and_bounded ladder top enumeration (model_mem_omega length) bounded proper graph object origin last
    ((by simp : last+3 ≤ 5+(last+3)).trans space) ((lt_iff_mem _ _).mp peakBound)
    (fun index inside => (data index inside).1)
    (fun index inside => reference.transfer_flags (data index inside).1 common graph object flagBounds
      after before (data index inside).2.1 (data index inside).2.2 flags) absent

end OpenTuring.Theory.NF.FiniteAxioms.Evaluation.ReversedEvaluations
