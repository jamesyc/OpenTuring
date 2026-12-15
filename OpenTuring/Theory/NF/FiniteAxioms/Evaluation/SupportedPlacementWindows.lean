module
public import OpenTuring.Theory.NF.FiniteAxioms.Evaluation.SupportedWindow
public import OpenTuring.Theory.NF.FiniteAxioms.Evaluation.SampleBounds

/-! The six-stage selector window extracted from an actual internally
finite increasing placement of proper tower levels. -/
@[expose] public section
namespace OpenTuring.Theory.NF.FiniteAxioms.Evaluation.SupportedWindow
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Recursion
open OpenTuring.OmegaInterpretation (arithmeticTranslation model_mem_omega lt_iff_mem)
open scoped FFL.FirstOrder.Arithmetic

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
local notation "N" => arithmeticTranslation.Model V
attribute [local irreducible] arithmeticTranslation

theorem window_of_enumeration {top : Ordinal V} {sample placement : V} {length base : N}
    (enumeration : OrdinalSample.Enumerates length.val sample placement)
    (space : 5 ≤ base) (endpoint : base+8 < length)
    (bounded : ∀ level ∈ sample, level ∈ succ (top : V))
    (proper : ∀ level ∈ sample, level ≠ 0) : Window top placement base := by
  have positionBound (index : Nat) (bound : index ≤ 8) : position base index < length :=
    (NaturalWindows.add_on_left (Nat.cast_le.mpr bound) base).trans_lt endpoint
  refine ⟨enumeration.length_eq.symm ▸ model_mem_omega length,space,
    SampleBounds.enumeration_position enumeration endpoint,?_,?_,?_⟩
  · intro index inside
    exact bounded _ (enumeration.value_mem (enumeration.length_eq ▸ inside))
  · intro index inside
    exact proper _ (enumeration.value_mem (enumeration.length_eq ▸ inside))
  · intro index
    apply (enumeration.increasing _ ((lt_iff_mem _ _).mp (positionBound index.val (by omega)))
      _ ((lt_iff_mem _ _).mp (positionBound (index.val+1) (by omega)))).mp
    apply (lt_iff_mem _ _).mp
    simp only [position,Nat.cast_add,Nat.cast_one,←add_assoc]
    exact lt_add_one _

end OpenTuring.Theory.NF.FiniteAxioms.Evaluation.SupportedWindow
