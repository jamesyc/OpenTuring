module
public import OpenTuring.SetTheory.Supported.TowerChainSupports
public import OpenTuring.SetTheory.Order.OrdinalSampleEnumeration
public import OpenTuring.SetTheory.Recursion.OmegaDefinability

/-! Actual descending level chains cut from increasing represented
placements. The segment length and all positions range over the complete
internal omega, not over an external finite list. -/
@[expose] public section
namespace OpenTuring.SetTheory.Supported
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Recursion
open OpenTuring.OmegaInterpretation (arithmeticTranslation projectOmega model_mem_omega lt_iff_mem val_add_one)
open scoped FFL.FirstOrder.Arithmetic

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
local notation "N" => arithmeticTranslation.Model V
attribute [local irreducible] arithmeticTranslation

noncomputable def reversedPosition (peak index : V) : V := (projectOmega peak-projectOmega index).val

theorem reversedPosition_defined : ℒₛₑₜ-function₂[V] (reversedPosition : V → V → V) := by
  apply Omega.liftFunction_defined (f := fun inputs : Fin 2 → N => inputs 0-inputs 1)
  apply Omega.arithmetic_definable
  definability

theorem reversedPosition_value (peak index : N) : reversedPosition peak.val index.val = (peak-index).val := by
  simp only [reversedPosition,Omega.project_value]

theorem descending_chain_exists {length sample placement pool : V}
    (enumeration : OrdinalSample.Enumerates length sample placement)
    (membersIn : ∀ level ∈ sample, level ∈ pool)
    (peak count : N) (room : count ≤ peak) (peakIn : peak.val ∈ length) :
    ∃ levels, LevelChain pool levels count.val ∧
      ∀ index ∈ succ count.val, znth levels index = znth placement (reversedPosition peak.val index) := by
  have entryDefined : ℒₛₑₜ-function₁[V] (fun index => znth placement (reversedPosition peak.val index)) :=
    Language.DefinableFunction₂.comp (F := znth) (Language.DefinableFunction.const placement)
      (Language.DefinableFunction₂.comp (hF := reversedPosition_defined)
        (Language.DefinableFunction.const peak.val) (Language.DefinableFunction.projection 0))
  obtain ⟨levels,seq,lengthEq,read⟩ := sequenceFromFunction
    (IsOrdinal.nat (ω_succ_closed (model_mem_omega count))) _ entryDefined
  have lengthOrdinal : IsOrdinal length := enumeration.length_eq ▸ isOrdinal_lh placement
  have reversedIn (index : V) : reversedPosition peak.val index ∈ length := by
    change (projectOmega peak.val-projectOmega index).val ∈ length
    rw [Omega.project_value]
    rcases lt_or_eq_of_le (show peak-projectOmega index ≤ peak from by simp) with before | same
    · exact lengthOrdinal.toIsTransitive.mem_trans ((lt_iff_mem _ _).mp before) peakIn
    · exact same.symm ▸ peakIn
  refine ⟨levels,⟨seq,lengthEq,model_mem_omega count,?_,?_⟩,read⟩
  · intro index inside
    rw [read index inside]
    have member := enumeration.value_mem (reversedIn index)
    exact ⟨enumeration.ordinals _ member,membersIn _ member⟩
  · intro index inside
    have indexNatural : index ∈ (ω : V) := IsTransitive.ω.mem_trans inside (model_mem_omega count)
    have nextIn := OpenTuring.OmegaInterpretation.omega_succ_lt_succ index count.val indexNatural (model_mem_omega count) inside
    have indexIn : index ∈ succ count.val := mem_succ_iff.mpr (.inr inside)
    rw [read (succ index) nextIn,read index indexIn]
    have smaller : projectOmega index < count := by
      apply (lt_iff_mem _ _).mpr
      simpa only [Omega.project_value_of_mem indexNatural] using inside
    have beforePeak : projectOmega index < peak := lt_of_lt_of_le smaller room
    have successor : (projectOmega index+1).val = succ index := by
      rw [val_add_one,Omega.project_value_of_mem indexNatural]
    have projectedSuccessor : projectOmega (succ index) = projectOmega index+1 := by
      rw [←successor,Omega.project_value]
    apply (enumeration.increasing _ (reversedIn (succ index)) _ (reversedIn index)).mp
    rw [reversedPosition,reversedPosition,Omega.project_value,projectedSuccessor]
    apply (lt_iff_mem _ _).mp
    have step : peak-(projectOmega index+1)+1 = peak-projectOmega index := by
      simpa only [zero_add,add_zero] using Arithmetic.sub_succ_add_succ beforePeak (0 : N)
    rw [←step]
    simp

end OpenTuring.SetTheory.Supported
