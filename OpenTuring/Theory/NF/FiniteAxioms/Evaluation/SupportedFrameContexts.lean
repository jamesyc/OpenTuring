module
public import OpenTuring.Theory.NF.FiniteAxioms.Evaluation.SupportedAlgebra
public import OpenTuring.Theory.NF.FiniteAxioms.Evaluation.MarkerWindowLocality
public import OpenTuring.SetTheory.Order.OrdinalSampleEnumeration
import Mathlib.Tactic.FinCases

/-! Valid four-level bad-support contexts for the concrete thirty-two
selector evaluator on an increasing ordinal sample. Typing is supplied
by the actual supported algebra, including its total fallback selectors. -/
@[expose] public section
namespace OpenTuring.Theory.NF.FiniteAxioms.Evaluation.MarkerColors
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.OmegaInterpretation (arithmeticTranslation model_mem_omega lt_iff_mem)
open OpenTuring.SetTheory.Recursion OpenTuring.SetTheory.Graphs
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Supported
open scoped FFL.FirstOrder.Arithmetic

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
local notation "N" => arithmeticTranslation.Model V
attribute [local irreducible] arithmeticTranslation
variable {order : DefinableGlobalWellOrder V} (ladder : ClosedLadder order) (top : Ordinal V)

theorem shift_previous_next (position : N) :
    NaturalOffsets.shift (-1) (position+1).val = position.val := by
  rw [NaturalOffsets.shift_value (-1) (position+1) (by simp [NaturalOffsets.permitted])]
  simp [NaturalOffsets.move]

theorem supported_frame_valid {length sample placement : V}
    (enumeration : OrdinalSample.Enumerates length sample placement)
    (finite : length ∈ (ω : V))
    (bounded : ∀ level ∈ sample, level ∈ succ (top : V))
    (proper : ∀ level ∈ sample, level ≠ 0)
    (code position : N) (endInside : (position+3).val ∈ length) :
    Tower.FourLevelFrame.Valid ladder top
      (frameContext (SupportedAlgebra.algebra ladder top) placement code.val (position+1).val) := by
  have inside (amount : Fin 4) : (position+(amount.val : N)).val ∈ length := by
    have bound : position+(amount.val : N) ≤ position+3 :=
      NaturalWindows.add_on_left (Nat.cast_le.mpr (Nat.le_of_lt_succ amount.isLt)) position
    rcases lt_or_eq_of_le bound with before | same
    · exact (IsOrdinal.nat finite).toIsTransitive.mem_trans ((lt_iff_mem _ _).mp before) endInside
    · exact same.symm ▸ endInside
  have atZero : position.val ∈ length := by
    have found := inside ⟨0,by decide⟩
    change (position+(0 : Nat)).val ∈ length at found
    simpa only [Nat.cast_zero,add_zero] using found
  have atOne : (position+1).val ∈ length := by
    have found := inside ⟨1,by decide⟩
    change (position+(1 : Nat)).val ∈ length at found
    simpa only [Nat.cast_one] using found
  have atTwo : (position+2).val ∈ length := inside ⟨2,by decide⟩
  have below01 : position.val ∈ (position+1).val := (lt_iff_mem _ _).mp (by simp)
  have below12 : (position+1).val ∈ (position+2).val :=
    (lt_iff_mem _ _).mp (by simpa only [add_assoc,one_add_one_eq_two] using (show position+1 < (position+1)+1 by simp))
  have below23 : (position+2).val ∈ (position+3).val :=
    (lt_iff_mem _ _).mp (by simpa only [add_assoc,show (2 : N)+1 = 3 from by rfl] using (show position+2 < (position+2)+1 by simp))
  let levels : Fin 4 → V := ![znth placement (position+3).val,znth placement (position+2).val,
    znth placement (position+1).val,znth placement position.val]
  have levelsBounded : ∀ i, levels i ∈ succ (top : V) := by
    intro i
    fin_cases i
    · exact bounded _ (enumeration.value_mem endInside)
    · exact bounded _ (enumeration.value_mem atTwo)
    · exact bounded _ (enumeration.value_mem atOne)
    · exact bounded _ (enumeration.value_mem atZero)
  have levelsProper : ∀ i, levels i ≠ 0 := by
    intro i
    fin_cases i
    · exact proper _ (enumeration.value_mem endInside)
    · exact proper _ (enumeration.value_mem atTwo)
    · exact proper _ (enumeration.value_mem atOne)
    · exact proper _ (enumeration.value_mem atZero)
  have levelsDescend : ∀ i : Fin 3, levels i.succ ∈ levels i.castSucc := by
    intro i
    fin_cases i
    · exact (enumeration.increasing _ atTwo _ endInside).mp below23
    · exact (enumeration.increasing _ atOne _ atTwo).mp below12
    · exact (enumeration.increasing _ atZero _ atOne).mp below01
  have objectType := SupportedAlgebra.eval_mem ladder top (enumeration.length_eq.symm ▸ finite)
    (fun index member => bounded _ (enumeration.value_mem (enumeration.length_eq ▸ member)))
    (fun index member => proper _ (enumeration.value_mem (enumeration.length_eq ▸ member)))
    code (enumeration.length_eq.symm ▸ atOne)
  have result := Tower.FourLevelFrame.valid_encode ladder top levels
    (SupportedAlgebra.eval ladder top placement code.val (position+1).val)
    levelsBounded levelsProper levelsDescend objectType
  have plus12 : (1 : N)+2 = 3 := by rw [add_comm]; rfl
  simpa only [frameContext,shift_two,NaturalOffsets.shift_one,shift_previous_next,add_assoc,
    one_add_one_eq_two,plus12,Tower.FourLevelFrame.make,levels,SupportedAlgebra.eval] using result

end OpenTuring.Theory.NF.FiniteAxioms.Evaluation.MarkerColors
