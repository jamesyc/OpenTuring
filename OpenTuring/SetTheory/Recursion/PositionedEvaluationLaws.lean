module
public import OpenTuring.SetTheory.Recursion.PositionedEvaluation

/-! Domain preservation and agreement for the represented positional
evaluator. Both proofs use definable induction over the host ordinals, so
they cover internally finite tables without assuming external well-foundedness. -/
@[expose] public section
namespace OpenTuring.SetTheory.Recursion.PositionedEvaluation
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory FFL.FirstOrder.SetTheory.Replacement
open OpenTuring.SetTheory.Graphs
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem eval_mem (decoder : BinaryDecoder V) (algebra : Algebra V)
    (domains : V → V → V) (domainsDefined : ℒₛₑₜ-function₂[V] domains) (context : V)
    (defaultMem : ∀ position ∈ algebra.positions context,
      algebra.default context position ∈ domains context position)
    (selectMem : ∀ code : Ordinal V, ∀ position ∈ algebra.positions context,
      Ready decoder algebra context code position → ∀ left right,
      left ∈ domains context (algebra.firstPosition context code position) →
      right ∈ domains context (algebra.secondPosition context code position) →
      algebra.select context code position left right ∈ domains context position)
    (code : Ordinal V) {position : V} (inside : position ∈ algebra.positions context) :
    eval decoder algebra context code position ∈ domains context position := by
  let _ := domainsDefined
  let _ := eval_defined decoder algebra
  have predicate : ℒₛₑₜ-predicate[V] (fun code => ∀ position ∈ algebra.positions context,
      eval decoder algebra context code position ∈ domains context position) := by definability
  have result : ∀ code : Ordinal V, ∀ position ∈ algebra.positions context,
      eval decoder algebra context code position ∈ domains context position := by
    apply transfinite_induction _ predicate
    intro code induction position inside
    by_cases ready : Ready decoder algebra context code position
    · rw [eval_branch decoder algebra context code inside ready]
      have children := decoder.decreases code code.ordinal ready.1
      exact selectMem code position inside ready _ _
        (induction (code.ordinal.of_mem children.1).toOrdinal children.1 _ ready.2.1)
        (induction (code.ordinal.of_mem children.2).toOrdinal children.2 _ ready.2.2)
    · rw [eval_default decoder algebra context code inside ready]
      exact defaultMem position inside
  exact result code position inside

theorem eval_agrees (decoder : BinaryDecoder V) (leftAlgebra rightAlgebra : Algebra V)
    (leftContext rightContext : V) (relation : V → V → V → Prop)
    (relationDefined : ℒₛₑₜ-relation₃[V] relation)
    (positions : ∀ code : Ordinal V, ∀ left right, relation code left right →
      left ∈ leftAlgebra.positions leftContext ∧ right ∈ rightAlgebra.positions rightContext)
    (ready : ∀ code : Ordinal V, ∀ left right, relation code left right →
      (Ready decoder leftAlgebra leftContext code left ↔ Ready decoder rightAlgebra rightContext code right))
    (defaults : ∀ code : Ordinal V, ∀ left right, relation code left right →
      leftAlgebra.default leftContext left = rightAlgebra.default rightContext right)
    (first : ∀ code : Ordinal V, ∀ left right, relation code left right →
      Ready decoder leftAlgebra leftContext code left →
      relation (decoder.first code) (leftAlgebra.firstPosition leftContext code left)
        (rightAlgebra.firstPosition rightContext code right))
    (second : ∀ code : Ordinal V, ∀ left right, relation code left right →
      Ready decoder leftAlgebra leftContext code left →
      relation (decoder.second code) (leftAlgebra.secondPosition leftContext code left)
        (rightAlgebra.secondPosition rightContext code right))
    (selects : ∀ code : Ordinal V, ∀ left right, relation code left right →
      Ready decoder leftAlgebra leftContext code left → ∀ firstValue secondValue,
      leftAlgebra.select leftContext code left firstValue secondValue =
        rightAlgebra.select rightContext code right firstValue secondValue)
    (code : Ordinal V) {left right : V} (related : relation code left right) :
    eval decoder leftAlgebra leftContext code left = eval decoder rightAlgebra rightContext code right := by
  let _ := relationDefined
  let _ := eval_defined decoder leftAlgebra
  let _ := eval_defined decoder rightAlgebra
  have predicate : ℒₛₑₜ-predicate[V] (fun code => ∀ left right, relation code left right →
      eval decoder leftAlgebra leftContext code left = eval decoder rightAlgebra rightContext code right) := by
    definability
  have result : ∀ code : Ordinal V, ∀ left right, relation code left right →
      eval decoder leftAlgebra leftContext code left = eval decoder rightAlgebra rightContext code right := by
    apply transfinite_induction _ predicate
    intro code induction left right related
    have present := positions code left right related
    by_cases active : Ready decoder leftAlgebra leftContext code left
    · rw [eval_branch decoder leftAlgebra leftContext code present.1 active,
        eval_branch decoder rightAlgebra rightContext code present.2 ((ready code left right related).mp active)]
      have children := decoder.decreases code code.ordinal active.1
      have firstEqual :
          eval decoder leftAlgebra leftContext (decoder.first code) (leftAlgebra.firstPosition leftContext code left) =
          eval decoder rightAlgebra rightContext (decoder.first code) (rightAlgebra.firstPosition rightContext code right) :=
        induction (code.ordinal.of_mem children.1).toOrdinal children.1 _ _ (first code left right related active)
      have secondEqual :
          eval decoder leftAlgebra leftContext (decoder.second code) (leftAlgebra.secondPosition leftContext code left) =
          eval decoder rightAlgebra rightContext (decoder.second code) (rightAlgebra.secondPosition rightContext code right) :=
        induction (code.ordinal.of_mem children.2).toOrdinal children.2 _ _ (second code left right related active)
      rw [firstEqual,secondEqual]
      exact selects code left right related active _ _
    · rw [eval_default decoder leftAlgebra leftContext code present.1 active,
        eval_default decoder rightAlgebra rightContext code present.2
          (fun there => active ((ready code left right related).mpr there))]
      exact defaults code left right related
  exact result code left right related

end OpenTuring.SetTheory.Recursion.PositionedEvaluation
