module
public import OpenTuring.Theory.NF.FiniteAxioms.Evaluation.InternalCodes
public import OpenTuring.Theory.NF.FiniteAxioms.Evaluation.Displacement
public import OpenTuring.SetTheory.Recursion.LocalEvaluationLocality
public import OpenTuring.SetTheory.Recursion.LocalEvaluationTyping

/-! The actual thirty-two-symbol evaluator in the fixed host universe.
Codes and placements are represented host objects; their sizes need not be
standard. The only external finite data are the literal displacement table
and the nine selector slots. -/
@[expose] public section
namespace OpenTuring.Theory.NF.FiniteAxioms.Evaluation.InternalEvaluation
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.OmegaInterpretation (arithmeticTranslation projectOmega model_mem_omega)
open OpenTuring.SetTheory.Recursion
open scoped FFL.FirstOrder.Arithmetic

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
local notation "N" => arithmeticTranslation.Model V

def neighborhood : List Int := [-5,-4,-3,-2,-1,0,1,2,3]
def firstOffsets (tag : Fin 32) : Int := (firstShift tag).offset
def secondOffsets (tag : Fin 32) : Int := (secondShift tag).offset

theorem first_bound (tag : Fin 32) : (firstOffsets tag).natAbs ≤ 3 := by
  unfold firstOffsets
  cases firstShift tag <;> decide

theorem second_bound (tag : Fin 32) : (secondOffsets tag).natAbs ≤ 3 := by
  unfold secondOffsets
  cases secondShift tag <;> decide

theorem neighborhood_bound (slot : Fin neighborhood.length) : (neighborhood.get slot).natAbs ≤ 5 := by
  revert slot
  decide

noncomputable def algebra (localAlgebra : LocalEvaluation.LocalAlgebra V) : PositionedEvaluation.Algebra V :=
  LocalEvaluation.algebra localAlgebra neighborhood firstOffsets secondOffsets
    InternalCodes.symbol InternalCodes.symbol_defined

noncomputable def eval (localAlgebra : LocalEvaluation.LocalAlgebra V) (placement code position : V) : V :=
  PositionedEvaluation.eval InternalCodes.decoder (algebra localAlgebra) placement code position

theorem eval_defined (localAlgebra : LocalEvaluation.LocalAlgebra V) : ℒₛₑₜ-function₃[V] (eval localAlgebra) :=
  PositionedEvaluation.eval_defined InternalCodes.decoder (algebra localAlgebra)

theorem eval_local (localAlgebra : LocalEvaluation.LocalAlgebra V) (left right : V)
    (code center other : N)
    (agreement : NaturalWindows.Agree left right (5*code+5) center other) :
    eval localAlgebra left code.val center.val = eval localAlgebra right code.val other.val := by
  exact LocalEvaluation.eval_local (width := 5) InternalCodes.decoder localAlgebra neighborhood firstOffsets secondOffsets
    InternalCodes.symbol InternalCodes.symbol_defined
    (fun _ recognized => by simpa only [Omega.natCast_value] using InternalCodes.symbol_finite recognized)
    (fun tag => (first_bound tag).trans (by decide))
    (fun tag => (second_bound tag).trans (by decide)) neighborhood_bound left right code center other agreement

theorem eval_null (localAlgebra : LocalEvaluation.LocalAlgebra V) (placement : V)
    (code : N) {position : V} (inside : position ∈ lh placement) (nullCode : ¬Codes.recognized code) :
    eval localAlgebra placement code.val position = localAlgebra.default (znth placement position) := by
  apply PositionedEvaluation.eval_default InternalCodes.decoder (algebra localAlgebra) placement
    (IsOrdinal.nat (model_mem_omega code)).toOrdinal inside
  intro active
  exact nullCode ((InternalCodes.recognized_value code).mp active.1)

theorem eval_mem (localAlgebra : LocalEvaluation.LocalAlgebra V)
    (domain : V → V) (domainDefined : ℒₛₑₜ-function₁[V] domain) (placement : V)
    (defaultClosed : ∀ position ∈ lh placement,
      localAlgebra.default (znth placement position) ∈ domain (znth placement position))
    (selectClosed : ∀ tag : Fin 32, ∀ position ∈ lh placement,
      NaturalOffsets.shift (firstOffsets tag) position ∈ lh placement →
      NaturalOffsets.shift (secondOffsets tag) position ∈ lh placement → ∀ first second,
      first ∈ domain (znth placement (NaturalOffsets.shift (firstOffsets tag) position)) →
      second ∈ domain (znth placement (NaturalOffsets.shift (secondOffsets tag) position)) →
      localAlgebra.select (tag.val : V) (Neighborhoods.graph neighborhood placement position) first second ∈
        domain (znth placement position))
    (code : N) {position : V} (inside : position ∈ lh placement) :
    eval localAlgebra placement code.val position ∈ domain (znth placement position) :=
  LocalEvaluation.eval_mem InternalCodes.decoder localAlgebra neighborhood firstOffsets secondOffsets
    InternalCodes.symbol InternalCodes.symbol_defined
    (fun _ recognized => by simpa only [Omega.natCast_value] using InternalCodes.symbol_finite recognized)
    domain domainDefined placement defaultClosed selectClosed (IsOrdinal.nat (model_mem_omega code)).toOrdinal inside

theorem eval_binary (localAlgebra : LocalEvaluation.LocalAlgebra V) (placement : V)
    (tag : Fin 32) (first second : N) {position : V} (inside : position ∈ lh placement)
    (firstInside : NaturalOffsets.shift (firstOffsets tag) position ∈ lh placement)
    (secondInside : NaturalOffsets.shift (secondOffsets tag) position ∈ lh placement) :
    eval localAlgebra placement (Numerical.binaryValue tag first second).val position =
      localAlgebra.select (tag.val : V) (Neighborhoods.graph neighborhood placement position)
        (eval localAlgebra placement first.val (NaturalOffsets.shift (firstOffsets tag) position))
        (eval localAlgebra placement second.val (NaturalOffsets.shift (secondOffsets tag) position)) := by
  have tagged : InternalCodes.symbol (Numerical.binaryValue tag first second).val = (tag.val : V) := by
    rw [InternalCodes.symbol_binary,Omega.natCast_value]
  have firstPosition := LocalEvaluation.algebra_first localAlgebra neighborhood firstOffsets secondOffsets
    InternalCodes.symbol InternalCodes.symbol_defined placement (Numerical.binaryValue tag first second).val position tag tagged
  have secondPosition := LocalEvaluation.algebra_second localAlgebra neighborhood firstOffsets secondOffsets
    InternalCodes.symbol InternalCodes.symbol_defined placement (Numerical.binaryValue tag first second).val position tag tagged
  have active : PositionedEvaluation.Ready InternalCodes.decoder (algebra localAlgebra) placement
      (Numerical.binaryValue tag first second).val position := by
    refine ⟨InternalCodes.recognized_binary tag first second,?_,?_⟩
    · exact firstPosition.symm ▸ firstInside
    · exact secondPosition.symm ▸ secondInside
  have equation := PositionedEvaluation.eval_branch InternalCodes.decoder (algebra localAlgebra) placement
    (IsOrdinal.nat (model_mem_omega (Numerical.binaryValue tag first second))).toOrdinal inside active
  change eval localAlgebra placement (Numerical.binaryValue tag first second).val position =
    localAlgebra.select (InternalCodes.symbol (Numerical.binaryValue tag first second).val)
      (Neighborhoods.graph neighborhood placement position)
      (eval localAlgebra placement (InternalCodes.decoder.first (Numerical.binaryValue tag first second).val)
        (OffsetTables.finiteLookup firstOffsets (InternalCodes.symbol (Numerical.binaryValue tag first second).val) position))
      (eval localAlgebra placement (InternalCodes.decoder.second (Numerical.binaryValue tag first second).val)
        (OffsetTables.finiteLookup secondOffsets (InternalCodes.symbol (Numerical.binaryValue tag first second).val) position)) at equation
  simpa only [InternalCodes.first_binary,InternalCodes.second_binary,tagged,OffsetTables.finiteLookup_value] using equation

end OpenTuring.Theory.NF.FiniteAxioms.Evaluation.InternalEvaluation
