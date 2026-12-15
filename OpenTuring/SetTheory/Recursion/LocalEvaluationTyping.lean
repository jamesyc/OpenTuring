module
public import OpenTuring.SetTheory.Recursion.LocalEvaluation

/-! Type preservation for local selectors. The required hypotheses concern
the default and the finite vocabulary's local operations on actual child
objects. Definable ordinal induction establishes typing for the entire
internally coded evaluation history. -/
@[expose] public section
namespace OpenTuring.SetTheory.Recursion.LocalEvaluation
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open PositionedEvaluation

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem eval_mem {count : Nat} (decoder : BinaryDecoder V)
    (localAlgebra : LocalAlgebra V) (neighborhood : List Int)
    (firstOffsets secondOffsets : Fin count → Int)
    (symbol : V → V) (symbolDefined : ℒₛₑₜ-function₁[V] symbol)
    (symbolRange : ∀ code, decoder.recognized code → ∃ tag : Fin count, symbol code = (tag.val : V))
    (domain : V → V) (domainDefined : ℒₛₑₜ-function₁[V] domain) (placement : V)
    (defaultClosed : ∀ position ∈ lh placement,
      localAlgebra.default (znth placement position) ∈ domain (znth placement position))
    (selectClosed : ∀ tag : Fin count, ∀ position ∈ lh placement,
      NaturalOffsets.shift (firstOffsets tag) position ∈ lh placement →
      NaturalOffsets.shift (secondOffsets tag) position ∈ lh placement → ∀ first second,
      first ∈ domain (znth placement (NaturalOffsets.shift (firstOffsets tag) position)) →
      second ∈ domain (znth placement (NaturalOffsets.shift (secondOffsets tag) position)) →
      localAlgebra.select (tag.val : V) (Neighborhoods.graph neighborhood placement position) first second ∈
        domain (znth placement position))
    (code : Ordinal V) {position : V} (inside : position ∈ lh placement) :
    eval decoder (algebra localAlgebra neighborhood firstOffsets secondOffsets symbol symbolDefined)
      placement code position ∈ domain (znth placement position) := by
  let actual := algebra localAlgebra neighborhood firstOffsets secondOffsets symbol symbolDefined
  have domainsDefined : ℒₛₑₜ-function₂[V] (fun placement position => domain (znth placement position)) :=
    Language.DefinableFunction₁.comp (hF := domainDefined) (by definability)
  apply PositionedEvaluation.eval_mem decoder actual
    (fun placement position => domain (znth placement position)) domainsDefined placement defaultClosed ?_ code inside
  intro index point present active first second firstIn secondIn
  obtain ⟨tag,tagged⟩ := symbolRange index active.1
  have firstPosition := algebra_first localAlgebra neighborhood firstOffsets secondOffsets
    symbol symbolDefined placement index point tag tagged
  have secondPosition := algebra_second localAlgebra neighborhood firstOffsets secondOffsets
    symbol symbolDefined placement index point tag tagged
  have firstPresent : NaturalOffsets.shift (firstOffsets tag) point ∈ lh placement := firstPosition ▸ active.2.1
  have secondPresent : NaturalOffsets.shift (secondOffsets tag) point ∈ lh placement := secondPosition ▸ active.2.2
  have firstTyped : first ∈ domain (znth placement (NaturalOffsets.shift (firstOffsets tag) point)) := firstPosition ▸ firstIn
  have secondTyped : second ∈ domain (znth placement (NaturalOffsets.shift (secondOffsets tag) point)) := secondPosition ▸ secondIn
  change localAlgebra.select (symbol index) (Neighborhoods.graph neighborhood placement point) first second ∈ _
  rw [tagged]
  exact selectClosed tag point present firstPresent secondPresent first second firstTyped secondTyped

end OpenTuring.SetTheory.Recursion.LocalEvaluation
