module
public import OpenTuring.SetTheory.Recursion.PositionedEvaluationLaws

/-! Relational transport for represented positional evaluation. Local
relations on defaults and binary selector outputs lift to the complete
evaluation table by definable ordinal induction. The relation may record
membership in different typed domains or an edge of an actual action graph.
No external well-foundedness of the host ordinals is assumed. -/
@[expose] public section
namespace OpenTuring.SetTheory.Recursion.PositionedEvaluation
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory FFL.FirstOrder.SetTheory.Replacement

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Relate two evaluations from local selector laws. The relation on values
can depend on the code and both positions; it is required to be definable so
that induction is available inside the host model. -/
theorem eval_relates (decoder : BinaryDecoder V) (leftAlgebra rightAlgebra : Algebra V)
    (leftContext rightContext : V) (positionRelation : V → V → V → Prop)
    (positionsDefined : ℒₛₑₜ-relation₃[V] positionRelation)
    (valueRelation : V → V → V → V → V → Prop)
    (valuesDefined : ℒₛₑₜ-relation₅[V] valueRelation)
    (positions : ∀ code : Ordinal V, ∀ left right, positionRelation code left right →
      left ∈ leftAlgebra.positions leftContext ∧ right ∈ rightAlgebra.positions rightContext)
    (ready : ∀ code : Ordinal V, ∀ left right, positionRelation code left right →
      (Ready decoder leftAlgebra leftContext code left ↔ Ready decoder rightAlgebra rightContext code right))
    (defaults : ∀ code : Ordinal V, ∀ left right, positionRelation code left right →
      valueRelation code left right (leftAlgebra.default leftContext left)
        (rightAlgebra.default rightContext right))
    (first : ∀ code : Ordinal V, ∀ left right, positionRelation code left right →
      Ready decoder leftAlgebra leftContext code left →
      positionRelation (decoder.first code) (leftAlgebra.firstPosition leftContext code left)
        (rightAlgebra.firstPosition rightContext code right))
    (second : ∀ code : Ordinal V, ∀ left right, positionRelation code left right →
      Ready decoder leftAlgebra leftContext code left →
      positionRelation (decoder.second code) (leftAlgebra.secondPosition leftContext code left)
        (rightAlgebra.secondPosition rightContext code right))
    (selects : ∀ code : Ordinal V, ∀ left right, positionRelation code left right →
      Ready decoder leftAlgebra leftContext code left →
      ∀ firstLeft firstRight secondLeft secondRight,
      valueRelation (decoder.first code) (leftAlgebra.firstPosition leftContext code left)
        (rightAlgebra.firstPosition rightContext code right) firstLeft firstRight →
      valueRelation (decoder.second code) (leftAlgebra.secondPosition leftContext code left)
        (rightAlgebra.secondPosition rightContext code right) secondLeft secondRight →
      valueRelation code left right
        (leftAlgebra.select leftContext code left firstLeft secondLeft)
        (rightAlgebra.select rightContext code right firstRight secondRight))
    (code : Ordinal V) {left right : V} (related : positionRelation code left right) :
    valueRelation code left right
      (eval decoder leftAlgebra leftContext code left)
      (eval decoder rightAlgebra rightContext code right) := by
  let _ := positionsDefined
  let _ := valuesDefined
  let _ := eval_defined decoder leftAlgebra
  let _ := eval_defined decoder rightAlgebra
  have relatedEvaluations : ℒₛₑₜ-relation₃[V] (fun code left right =>
      valueRelation code left right
        (eval decoder leftAlgebra leftContext code left)
        (eval decoder rightAlgebra rightContext code right)) :=
    Language.DefinableRel₅.comp (hP := valuesDefined)
      (by definability) (by definability) (by definability) (by definability) (by definability)
  have predicate : ℒₛₑₜ-predicate[V] (fun code => ∀ left right,
      positionRelation code left right → valueRelation code left right
        (eval decoder leftAlgebra leftContext code left)
        (eval decoder rightAlgebra rightContext code right)) := by
    apply Language.Definable.all
    apply Language.Definable.all
    apply Language.Definable.imp
    · exact Language.DefinableRel₃.comp (hP := positionsDefined)
        (by definability) (by definability) (by definability)
    · exact Language.DefinableRel₃.comp (hP := relatedEvaluations)
        (by definability) (by definability) (by definability)
  have result : ∀ code : Ordinal V, ∀ left right,
      positionRelation code left right → valueRelation code left right
        (eval decoder leftAlgebra leftContext code left)
        (eval decoder rightAlgebra rightContext code right) := by
    apply transfinite_induction _ predicate
    intro code induction left right related
    have present := positions code left right related
    by_cases active : Ready decoder leftAlgebra leftContext code left
    · rw [eval_branch decoder leftAlgebra leftContext code present.1 active,
        eval_branch decoder rightAlgebra rightContext code present.2 ((ready code left right related).mp active)]
      have children := decoder.decreases code code.ordinal active.1
      exact selects code left right related active _ _ _ _
        (induction (code.ordinal.of_mem children.1).toOrdinal children.1 _ _
          (first code left right related active))
        (induction (code.ordinal.of_mem children.2).toOrdinal children.2 _ _
          (second code left right related active))
    · rw [eval_default decoder leftAlgebra leftContext code present.1 active,
        eval_default decoder rightAlgebra rightContext code present.2
          (fun there => active ((ready code left right related).mpr there))]
      exact defaults code left right related
  exact result code left right related

/-- A definable family of maps commuting with the local selector operations
commutes with evaluation. This includes automorphism actions whose map at a
position is the value of a represented permutation graph. -/
theorem eval_commutes (decoder : BinaryDecoder V) (leftAlgebra rightAlgebra : Algebra V)
    (leftContext rightContext : V) (positionRelation : V → V → V → Prop)
    (positionsDefined : ℒₛₑₜ-relation₃[V] positionRelation)
    (transform : V → V → V) (transformDefined : ℒₛₑₜ-function₂[V] transform)
    (positions : ∀ code : Ordinal V, ∀ left right, positionRelation code left right →
      left ∈ leftAlgebra.positions leftContext ∧ right ∈ rightAlgebra.positions rightContext)
    (ready : ∀ code : Ordinal V, ∀ left right, positionRelation code left right →
      (Ready decoder leftAlgebra leftContext code left ↔ Ready decoder rightAlgebra rightContext code right))
    (defaults : ∀ code : Ordinal V, ∀ left right, positionRelation code left right →
      transform left (leftAlgebra.default leftContext left) = rightAlgebra.default rightContext right)
    (first : ∀ code : Ordinal V, ∀ left right, positionRelation code left right →
      Ready decoder leftAlgebra leftContext code left →
      positionRelation (decoder.first code) (leftAlgebra.firstPosition leftContext code left)
        (rightAlgebra.firstPosition rightContext code right))
    (second : ∀ code : Ordinal V, ∀ left right, positionRelation code left right →
      Ready decoder leftAlgebra leftContext code left →
      positionRelation (decoder.second code) (leftAlgebra.secondPosition leftContext code left)
        (rightAlgebra.secondPosition rightContext code right))
    (selects : ∀ code : Ordinal V, ∀ left right, positionRelation code left right →
      Ready decoder leftAlgebra leftContext code left → ∀ firstValue secondValue,
      transform left (leftAlgebra.select leftContext code left firstValue secondValue) =
        rightAlgebra.select rightContext code right
          (transform (leftAlgebra.firstPosition leftContext code left) firstValue)
          (transform (leftAlgebra.secondPosition leftContext code left) secondValue))
    (code : Ordinal V) {left right : V} (related : positionRelation code left right) :
    transform left (eval decoder leftAlgebra leftContext code left) =
      eval decoder rightAlgebra rightContext code right := by
  let _ := transformDefined
  apply eval_relates decoder leftAlgebra rightAlgebra leftContext rightContext
    positionRelation positionsDefined
    (fun _ left _ firstValue secondValue => transform left firstValue = secondValue)
    (by definability) positions ready defaults first second ?_ code related
  intro index source target present active firstLeft firstRight secondLeft secondRight firstEq secondEq
  change transform (leftAlgebra.firstPosition leftContext index source) firstLeft = firstRight at firstEq
  change transform (leftAlgebra.secondPosition leftContext index source) secondLeft = secondRight at secondEq
  rw [← firstEq,← secondEq]
  exact selects index source target present active firstLeft secondLeft

end OpenTuring.SetTheory.Recursion.PositionedEvaluation
