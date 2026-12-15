module
public import OpenTuring.Theory.NF.FiniteAxioms.Evaluation.CantorianFlagRelations
public import OpenTuring.Theory.NF.FiniteAxioms.Evaluation.SupportedFrameContexts
public import OpenTuring.SetTheory.Supported.ReversedPositions
import Mathlib.Tactic.FinCases

/-! The actual evaluated graph and set families on a reversed internally
finite placement. Fixed-offset readback identifies each relation with the
concrete singleton graph read from the three positive flags. -/
@[expose] public section
namespace OpenTuring.Theory.NF.FiniteAxioms.Evaluation.ReversedEvaluations
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.Actions
open OpenTuring.SetTheory.Supported OpenTuring.SetTheory.Supported.Tower
open OpenTuring.SetTheory.Recursion
open OpenTuring.SetTheory.Coding.FormulaWords
open OpenTuring.OmegaInterpretation (arithmeticTranslation projectOmega model_mem_omega lt_iff_mem val_add_one val_zero ofNat_mem_of_lt)
open SupportedWindow
open scoped FFL.FirstOrder.Arithmetic

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
local notation "N" => arithmeticTranslation.Model V
attribute [local irreducible] arithmeticTranslation
variable {order : DefinableGlobalWellOrder V} (ladder : ClosedLadder order) (top : Ordinal V)

noncomputable def family (placement code peak : V) (offset : Nat) (index : V) : V :=
  SupportedAlgebra.eval ladder top placement code (reversedPosition peak (indexSuccessor offset index))

theorem family_defined (placement code peak : V) (offset : Nat) :
    ℒₛₑₜ-function₁[V] (family ladder top placement code peak offset) :=
  Language.DefinableFunction₃.comp (hF := SupportedAlgebra.eval_defined ladder top)
    (Language.DefinableFunction.const placement) (Language.DefinableFunction.const code)
    (Language.DefinableFunction₂.comp (hF := reversedPosition_defined)
      (Language.DefinableFunction.const peak) (indexSuccessor_defined offset))

theorem family_local (placement : V) (code peak index : N) (room : index+4 ≤ peak)
    {offset : Nat} (inside : offset ≤ 4) :
    family ladder top placement code.val peak.val offset index.val =
      evalAt ladder top placement (peak-(index+4)) code (4-offset) := by
  unfold family evalAt position
  rw [reversed_indexSuccessor,sub_local_offset peak index room inside]

theorem family_next (placement code peak index : V) :
    family ladder top placement code peak 2 (succ index) = family ladder top placement code peak 3 index := rfl

theorem family_initial (placement : V) (code origin : N) {offset : Nat} (inside : offset ≤ 4) :
    family ladder top placement code.val (origin+4).val offset 0 =
      evalAt ladder top placement origin code (4-offset) := by
  have localRead := family_local ladder top placement code (origin+4) (0 : N)
    (by simp : (0 : N)+4 ≤ origin+4) inside
  simpa only [val_zero,zero_add,Arithmetic.add_sub_self] using localRead

theorem family_typed {length sample placement : V}
    (enumeration : OrdinalSample.Enumerates length sample placement) (finite : length ∈ (ω : V))
    (bounded : ∀ stage ∈ sample, stage ∈ succ (top : V)) (proper : ∀ stage ∈ sample, stage ≠ 0)
    (code peak : N) (peakIn : peak.val ∈ length) (offset : Nat) (index : V) :
    family ladder top placement code.val peak.val offset index ∈ value (types ladder top)
      (znth placement (reversedPosition peak.val (indexSuccessor offset index))) :=
  SupportedAlgebra.eval_mem ladder top (enumeration.length_eq.symm ▸ finite)
    (fun _ inside => bounded _ (enumeration.value_mem (enumeration.length_eq ▸ inside)))
    (fun _ inside => proper _ (enumeration.value_mem (enumeration.length_eq ▸ inside))) code
    (enumeration.length_eq.symm ▸ reversed_position_available (IsOrdinal.nat finite) peakIn _)

theorem frameContext_fixed (placement : V) (code origin : N) :
    MarkerColors.frameContext (SupportedAlgebra.algebra ladder top) placement code.val (origin+2).val =
      FourLevelFrame.make (level placement origin 4) (level placement origin 3)
        (level placement origin 2) (level placement origin 1) (evalAt ladder top placement origin code 2) := by
  unfold MarkerColors.frameContext
  have shiftTwo : NaturalOffsets.shift 2 (origin+2).val = (origin+4).val := by
    simpa only [Nat.cast_ofNat] using NaturalOffsets.shift_fixed origin 2 4 2 (by decide) (by decide)
  have shiftOne : NaturalOffsets.shift 1 (origin+2).val = (origin+3).val := by
    simpa only [Nat.cast_ofNat] using NaturalOffsets.shift_fixed origin 2 3 1 (by decide) (by decide)
  have shiftBack : NaturalOffsets.shift (-1) (origin+2).val = (origin+1).val := by
    simpa only [Nat.cast_ofNat,Nat.cast_one] using NaturalOffsets.shift_fixed origin 2 1 (-1) (by decide) (by decide)
  rw [shiftTwo,shiftOne,shiftBack]
  simp only [level,position,evalAt,SupportedAlgebra.eval,Nat.cast_ofNat,Nat.cast_one]

theorem initial_frame_context {placement levels last : V} (code origin : N)
    (chain : LevelChain (pool ladder top) levels (indexSuccessor 3 last)) (natural : last ∈ (ω : V))
    (read : ∀ i ∈ succ (indexSuccessor 3 last), znth levels i =
      znth placement (reversedPosition (origin+4).val i)) :
    FourLevelFrame.prefixContext levels (family ladder top placement code.val (origin+4).val 2 0) =
      MarkerColors.frameContext (SupportedAlgebra.algebra ladder top) placement code.val (origin+2).val := by
  have atThree : (3 : V) ∈ succ (indexSuccessor 3 last) :=
    indexSuccessor_mem 3 zero_mem_ω (ω_succ_closed natural) ((cases_mem_succ_nat natural).1)
  have prefixIncluded := chain.prefix_subset atThree
  have fixedRead (i : Fin 4) : znth levels (i.val : V) = level placement origin (4-i.val) := by
    have inside : (i.val : V) ∈ succ (indexSuccessor 3 last) := by
      rw [←chain.length]
      apply prefixIncluded
      exact ofNat_mem_of_lt i.isLt
    rw [read _ inside,←Omega.natCast_value i.val,reversedPosition_value]
    have offset := sub_fixed_offset origin (by omega : i.val ≤ 4)
    simp only [Nat.cast_ofNat] at offset
    rw [offset]
    rfl
  rw [FourLevelFrame.prefixContext_eq_encode ladder top chain atThree,
    family_initial ladder top placement code origin (by decide : 2 ≤ 4),frameContext_fixed]
  unfold FourLevelFrame.make
  congr 1
  funext i
  fin_cases i <;> exact fixedRead _

end OpenTuring.Theory.NF.FiniteAxioms.Evaluation.ReversedEvaluations
