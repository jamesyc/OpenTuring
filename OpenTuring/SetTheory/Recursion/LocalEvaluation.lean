module
public import OpenTuring.SetTheory.Recursion.Neighborhoods
public import OpenTuring.SetTheory.Recursion.PositionedEvaluationLaws

/-! A local selector interface for represented evaluation. A selector sees
the operation symbol, the actual finite graph of neighboring levels, and
the two already evaluated child objects. Its definition cannot inspect the
rest of the placement. The resulting evaluator still recurses over the
host's complete ordinal history. -/
@[expose] public section
namespace OpenTuring.SetTheory.Recursion.LocalEvaluation
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

structure LocalAlgebra (V : Type) [SetStructure V] where
  default : V → V
  select : V → V → V → V → V
  default_defined : ℒₛₑₜ-function₁[V] default
  select_defined : ℒₛₑₜ-function₄[V] select

noncomputable def algebra {count : Nat} (localAlgebra : LocalAlgebra V)
    (neighborhood : List Int) (firstOffsets secondOffsets : Fin count → Int)
    (symbol : V → V) (symbolDefined : ℒₛₑₜ-function₁[V] symbol) :
    PositionedEvaluation.Algebra V where
  positions := lh
  default placement position := localAlgebra.default (znth placement position)
  firstPosition _ code position := OffsetTables.finiteLookup firstOffsets (symbol code) position
  secondPosition _ code position := OffsetTables.finiteLookup secondOffsets (symbol code) position
  select placement code position first second :=
    localAlgebra.select (symbol code) (Neighborhoods.graph neighborhood placement position) first second
  positions_defined := by definability
  default_defined := Language.DefinableFunction₁.comp (hF := localAlgebra.default_defined) (by definability)
  firstPosition_defined := Language.DefinableFunction₂.comp
    (hF := OffsetTables.finiteLookup_defined firstOffsets)
    (Language.DefinableFunction₁.comp (hF := symbolDefined) (Language.DefinableFunction.projection 1))
    (Language.DefinableFunction.projection 2)
  secondPosition_defined := Language.DefinableFunction₂.comp
    (hF := OffsetTables.finiteLookup_defined secondOffsets)
    (Language.DefinableFunction₁.comp (hF := symbolDefined) (Language.DefinableFunction.projection 1))
    (Language.DefinableFunction.projection 2)
  select_defined := Language.DefinableFunction₄.comp (hF := localAlgebra.select_defined)
    (Language.DefinableFunction₁.comp (hF := symbolDefined) (Language.DefinableFunction.projection 1))
    (Language.DefinableFunction₂.comp (hF := Neighborhoods.graph_defined neighborhood)
      (Language.DefinableFunction.projection 0) (Language.DefinableFunction.projection 2))
    (Language.DefinableFunction.projection 3) (Language.DefinableFunction.projection 4)

theorem algebra_first {count : Nat} (localAlgebra : LocalAlgebra V)
    (neighborhood : List Int) (firstOffsets secondOffsets : Fin count → Int)
    (symbol : V → V) (symbolDefined : ℒₛₑₜ-function₁[V] symbol)
    (placement code position : V) (tag : Fin count) (tagged : symbol code = (tag.val : V)) :
    (algebra localAlgebra neighborhood firstOffsets secondOffsets symbol symbolDefined).firstPosition
      placement code position = NaturalOffsets.shift (firstOffsets tag) position := by
  change OffsetTables.finiteLookup firstOffsets (symbol code) position = _
  rw [tagged,OffsetTables.finiteLookup_value]

theorem algebra_second {count : Nat} (localAlgebra : LocalAlgebra V)
    (neighborhood : List Int) (firstOffsets secondOffsets : Fin count → Int)
    (symbol : V → V) (symbolDefined : ℒₛₑₜ-function₁[V] symbol)
    (placement code position : V) (tag : Fin count) (tagged : symbol code = (tag.val : V)) :
    (algebra localAlgebra neighborhood firstOffsets secondOffsets symbol symbolDefined).secondPosition
      placement code position = NaturalOffsets.shift (secondOffsets tag) position := by
  change OffsetTables.finiteLookup secondOffsets (symbol code) position = _
  rw [tagged,OffsetTables.finiteLookup_value]

end OpenTuring.SetTheory.Recursion.LocalEvaluation
