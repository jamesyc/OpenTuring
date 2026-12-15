module
public import OpenTuring.SetTheory.Recursion.LocalEvaluation
public import OpenTuring.SetTheory.Recursion.LocalWindows

/-! Translation locality for the actual internally coded evaluator. The
proof uses the definable relation of agreement on a radius w*n+w interval.
The decreasing decoder and fixed displacement bounds imply agreement at
both recursive requests. Selectors need no automorphism invariance: their
neighborhood graphs and actual child values are literally equal. -/
@[expose] public section
namespace OpenTuring.SetTheory.Recursion.LocalEvaluation
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.OmegaInterpretation (arithmeticTranslation projectOmega model_mem_omega)
open scoped FFL.FirstOrder.Arithmetic
open PositionedEvaluation LocalWindows

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
local notation "N" => arithmeticTranslation.Model V
attribute [local irreducible] arithmeticTranslation

theorem eval_local {count width : Nat} (decoder : BinaryDecoder V)
    (localAlgebra : LocalAlgebra V) (neighborhood : List Int)
    (firstOffsets secondOffsets : Fin count → Int)
    (symbol : V → V) (symbolDefined : ℒₛₑₜ-function₁[V] symbol)
    (symbolRange : ∀ code, decoder.recognized code → ∃ tag : Fin count, symbol code = (tag.val : V))
    (firstBound : ∀ tag, (firstOffsets tag).natAbs ≤ width)
    (secondBound : ∀ tag, (secondOffsets tag).natAbs ≤ width)
    (neighborhoodBound : ∀ slot : Fin neighborhood.length, (neighborhood.get slot).natAbs ≤ width)
    (left right : V) (code center other : N)
    (agreement : NaturalWindows.Agree left right (radius width code) center other) :
    eval decoder (algebra localAlgebra neighborhood firstOffsets secondOffsets symbol symbolDefined) left code.val center.val =
      eval decoder (algebra localAlgebra neighborhood firstOffsets secondOffsets symbol symbolDefined) right code.val other.val := by
  let actual := algebra localAlgebra neighborhood firstOffsets secondOffsets symbol symbolDefined
  have readiness : ∀ index source target, Related width left right index source target →
      decoder.recognized index → Ready decoder actual left index source ∧ Ready decoder actual right index target := by
    intro index source target related active
    obtain ⟨tag,tagged⟩ := symbolRange index active
    have firstEntries := related.entries (firstBound tag)
    have secondEntries := related.entries (secondBound tag)
    refine ⟨⟨active,?_,?_⟩,⟨active,?_,?_⟩⟩
    · change OffsetTables.finiteLookup firstOffsets (symbol index) source ∈ lh left
      rw [tagged,OffsetTables.finiteLookup_value]
      exact firstEntries.1
    · change OffsetTables.finiteLookup secondOffsets (symbol index) source ∈ lh left
      rw [tagged,OffsetTables.finiteLookup_value]
      exact secondEntries.1
    · change OffsetTables.finiteLookup firstOffsets (symbol index) target ∈ lh right
      rw [tagged,OffsetTables.finiteLookup_value]
      exact firstEntries.2.1
    · change OffsetTables.finiteLookup secondOffsets (symbol index) target ∈ lh right
      rw [tagged,OffsetTables.finiteLookup_value]
      exact secondEntries.2.1
  apply eval_agrees decoder actual actual left right (Related width left right)
    (related_defined width left right) ?_ ?_ ?_ ?_ ?_ ?_
    (IsOrdinal.nat (model_mem_omega code)).toOrdinal
    (left := center.val) (right := other.val)
    (by
      change Related width left right code.val center.val other.val
      refine ⟨model_mem_omega code,model_mem_omega center,model_mem_omega other,?_⟩
      simpa only [Omega.project_value] using agreement)
  · intro index source target related
    exact related.positions
  · intro index source target related
    exact ⟨fun active => (readiness index source target related active.1).2,
      fun active => (readiness index source target related active.1).1⟩
  · intro index source target related
    exact congrArg localAlgebra.default related.centers
  · intro index source target related active
    obtain ⟨tag,tagged⟩ := symbolRange index active.1
    have child := related.shifted (decoder.decreases index index.ordinal active.1).1 (firstBound tag)
    simpa only [actual,algebra_first _ _ _ _ _ _ _ _ _ tag tagged] using child
  · intro index source target related active
    obtain ⟨tag,tagged⟩ := symbolRange index active.1
    have child := related.shifted (decoder.decreases index index.ordinal active.1).2 (secondBound tag)
    simpa only [actual,algebra_second _ _ _ _ _ _ _ _ _ tag tagged] using child
  · intro index source target related _ firstValue secondValue
    have graphs := Neighborhoods.graph_agrees neighborhood related.2.2.2
      (fun slot => (Nat.cast_le.mpr (neighborhoodBound slot)).trans (base_le_radius width _))
    have same : Neighborhoods.graph neighborhood left source = Neighborhoods.graph neighborhood right target := by
      simpa only [Omega.project_value_of_mem related.2.1,Omega.project_value_of_mem related.2.2.1] using graphs
    change localAlgebra.select (symbol index) (Neighborhoods.graph neighborhood left source) firstValue secondValue =
      localAlgebra.select (symbol index) (Neighborhoods.graph neighborhood right target) firstValue secondValue
    rw [same]

end OpenTuring.SetTheory.Recursion.LocalEvaluation
