module
public import OpenTuring.Theory.NF.FiniteAxioms.Syntax
public import OpenTuring.Theory.NF.FiniteAxioms.Evaluation.CoreSelectorLaws

/-! The twenty-two pure membership clauses at their actual finite type
assignments. Every operation below is the concrete supported-tower
construction. The proof uses typed comprehension, extensionality and the
bounded witness specifications; no clause-satisfaction premise occurs. -/
@[expose] public section
namespace OpenTuring.Theory.NF.FiniteAxioms.Evaluation.CoreTypedClauses
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Supported
open OpenTuring.SetTheory.Supported.Tower
open OpenTuring.SetTheory.Supported.Tower.TypedOperations
open OpenTuring.SetTheory.Supported.Tower.TypedRelations

def variableSorts : CoreClause → Fin 4 → Fin 6
  | .e1 | .e2 | .e4a | .e4b | .m2 | .m3 => ![0,0,0,0]
  | .e3 => ![0,0,1,1]
  | .m1 | .m4 | .m13a | .m13b => ![1,1,0,0]
  | .m5 | .m12a | .m12b => ![1,0,0,0]
  | .m6 | .m7 | .m8 | .m11 => ![3,0,0,0]
  | .m9a | .m9b => ![1,2,0,0]
  | .m10a => ![4,0,1,0]
  | .m10b => ![4,0,0,0]

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {order : DefinableGlobalWellOrder V} (ladder : ClosedLadder order) (top : Ordinal V)

abbrev firstTwo (levels : Fin 6 → V) : Fin 2 → V := prefixLevels levels (by decide : 0 ≤ 4)
abbrev firstThree (levels : Fin 6 → V) : Fin 3 → V := prefixLevels levels (by decide : 1 ≤ 4)
abbrev firstFour (levels : Fin 6 → V) : Fin 4 → V := prefixLevels levels (by decide : 2 ≤ 4)
abbrev firstFive (levels : Fin 6 → V) : Fin 5 → V := prefixLevels levels (by decide : 3 ≤ 4)

def member (levels : Fin 6 → V) (sort : Fin 6) (point object : V) : Prop :=
  point ∈ objectExtension (pool ladder top) (books ladder top) (decoders ladder top) object (levels sort)

noncomputable def pair0 (levels : Fin 6 → V) : V → V → V :=
  orderedObject ladder top (levels 0) (levels 1) (levels 2)

noncomputable def pair1 (levels : Fin 6 → V) : V → V → V :=
  orderedObject ladder top (levels 1) (levels 2) (levels 3)

noncomputable def projection (levels : Fin 6 → V) (first : Bool) : V → V :=
  pairProjection ladder top first (levels 0) (levels 1) (levels 2)

def meaning (levels : Fin 6 → V) (env : Fin 4 → V) : CoreClause → Prop
  | .e1 => env 0 = env 0
  | .e2 => env 0 = env 1 ∧ env 0 = env 2 → env 1 = env 2
  | .e3 => env 0 = env 1 ∧ env 2 = env 3 ∧ member ladder top levels 0 (env 0) (env 2) →
      member ladder top levels 0 (env 1) (env 3)
  | .e4a => env 0 = env 1 → singletonObject (levels 0) (env 0) = singletonObject (levels 0) (env 1)
  | .e4b => env 0 = env 1 ∧ env 2 = env 3 →
      unorderedObject ladder top (levels 0) (levels 1) (env 0) (env 2) =
        unorderedObject ladder top (levels 0) (levels 1) (env 1) (env 3)
  | .m1 => (member ladder top levels 0 (differenceWitness ladder top (firstTwo levels) (env 0) (env 1)) (env 0) ↔
      member ladder top levels 0 (differenceWitness ladder top (firstTwo levels) (env 0) (env 1)) (env 1)) → env 0 = env 1
  | .m2 => member ladder top levels 0 (env 1) (singletonObject (levels 0) (env 0)) ↔ env 1 = env 0
  | .m3 => member ladder top levels 0 (env 2) (unorderedObject ladder top (levels 0) (levels 1) (env 0) (env 1)) ↔
      env 2 = env 0 ∨ env 2 = env 1
  | .m4 => member ladder top levels 0 (env 2) (intersectionObject ladder top (levels 0) (levels 1) (env 0) (env 1)) ↔
      member ladder top levels 0 (env 2) (env 0) ∧ member ladder top levels 0 (env 2) (env 1)
  | .m5 => member ladder top levels 0 (env 1) (complementObject ladder top (levels 0) (levels 1) (env 0)) ↔
      ¬member ladder top levels 0 (env 1) (env 0)
  | .m6 => member ladder top levels 3 (pair1 ladder top levels (singletonObject (levels 0) (env 1))
        (singletonObject (levels 0) (env 2))) (singletonLiftObject ladder top (firstFive levels) (env 0)) ↔
      member ladder top levels 2 (pair0 ladder top levels (env 1) (env 2)) (env 0)
  | .m7 => member ladder top levels 4 (tripleObject ladder top levels (env 1) (env 2) (env 3))
      (tripleProjectionObject ladder top true levels (env 0)) ↔
      member ladder top levels 2 (pair0 ladder top levels (env 1) (env 3)) (env 0)
  | .m8 => member ladder top levels 4 (tripleObject ladder top levels (env 1) (env 2) (env 3))
      (tripleProjectionObject ladder top false levels (env 0)) ↔
      member ladder top levels 2 (pair0 ladder top levels (env 1) (env 2)) (env 0)
  | .m9a => member ladder top levels 2 (env 1) (verticalCylinderObject ladder top (firstFour levels) (env 0)) →
      env 1 = pair0 ladder top levels (projection ladder top levels true (env 1)) (projection ladder top levels false (env 1)) ∧
        member ladder top levels 0 (projection ladder top levels false (env 1)) (env 0)
  | .m9b => env 1 = pair0 ladder top levels (env 2) (env 3) ∧ member ladder top levels 0 (env 3) (env 0) →
      member ladder top levels 2 (env 1) (verticalCylinderObject ladder top (firstFour levels) (env 0))
  | .m10a => member ladder top levels 0 (env 1) (universalColumnObject ladder top (firstFive levels) (env 0)) →
      member ladder top levels 3 (pair1 ladder top levels (env 2) (singletonObject (levels 0) (env 1))) (env 0)
  | .m10b => member ladder top levels 3 (pair1 ladder top levels
      (universalFailureWitness ladder top (firstFive levels) (env 1) (env 0)) (singletonObject (levels 0) (env 1))) (env 0) →
      member ladder top levels 0 (env 1) (universalColumnObject ladder top (firstFive levels) (env 0))
  | .m11 => member ladder top levels 2 (pair0 ladder top levels (env 1) (env 2))
      (converseObject ladder top (firstFour levels) (env 0)) ↔
      member ladder top levels 2 (pair0 ladder top levels (env 2) (env 1)) (env 0)
  | .m12a => member ladder top levels 1 (env 0) (singletonClassObject ladder top (firstThree levels)) →
      env 0 = singletonObject (levels 0) (singletonPreimageObject ladder top (firstTwo levels) (env 0))
  | .m12b => env 0 = singletonObject (levels 0) (env 1) →
      member ladder top levels 1 (env 0) (singletonClassObject ladder top (firstThree levels))
  | .m13a => member ladder top levels 3 (pair1 ladder top levels (env 0) (env 1))
      (subsetRelationObject ladder top (firstFive levels)) ∧ member ladder top levels 0 (env 2) (env 0) →
      member ladder top levels 0 (env 2) (env 1)
  | .m13b => (member ladder top levels 0 (relativeDifferenceWitness ladder top (firstTwo levels) (env 0) (env 1)) (env 0) →
      member ladder top levels 0 (relativeDifferenceWitness ladder top (firstTwo levels) (env 0) (env 1)) (env 1)) →
      member ladder top levels 3 (pair1 ladder top levels (env 0) (env 1)) (subsetRelationObject ladder top (firstFive levels))

theorem meaning_holds {levels : Fin 6 → V} (slice : ProperSlice top levels) (clause : CoreClause)
    (env : Fin 4 → V) (typed : TypedEnvironment ladder top levels (variableSorts clause) env) :
    meaning ladder top levels env clause := by
  classical
  have two := slice.prefix (by decide : 0 ≤ 4)
  have three := slice.prefix (by decide : 1 ≤ 4)
  have four := slice.prefix (by decide : 2 ≤ 4)
  have five := slice.prefix (by decide : 3 ≤ 4)
  cases clause with
  | e1 => rfl
  | e2 => exact fun both => both.1.symm.trans both.2
  | e3 =>
    rintro ⟨sameFirst,sameSecond,inside⟩
    exact sameFirst ▸ sameSecond ▸ inside
  | e4a => exact fun same => congrArg (singletonObject (levels 0)) same
  | e4b =>
    rintro ⟨sameFirst,sameSecond⟩
    exact congrArg₂ (unorderedObject ladder top (levels 0) (levels 1)) sameFirst sameSecond
  | m1 =>
    intro sameMembership
    by_contra different
    exact differenceWitness_spec ladder top two (typed 0) (typed 1) different sameMembership
  | m2 =>
    change _ ∈ objectExtension _ _ _ _ _ ↔ _
    rw [singletonObject_extension,mem_singleton_iff]
  | m3 =>
    change _ ∈ objectExtension _ _ _ _ _ ↔ _
    rw [unordered_extension ladder top (slice.bounded 1) (slice.proper 0) (slice.increases 0) (typed 0) (typed 1),
      mem_insert,mem_singleton_iff]
  | m4 =>
    change _ ∈ objectExtension _ _ _ _ _ ↔ _
    rw [intersection_extension ladder top (slice.bounded 1) (slice.proper 0) (slice.increases 0) (typed 0) (typed 1),mem_inter_iff]
    rfl
  | m5 =>
    change _ ∈ objectExtension _ _ _ _ _ ↔ _
    rw [complement_extension ladder top (slice.bounded 1) (slice.proper 0) (slice.increases 0) (typed 0),mem_sdiff_iff]
    exact and_iff_right (typed 1)
  | m6 => exact singletonLift_pair ladder top five (typed 0) (typed 1) (typed 2)
  | m7 => exact tripleProjection_triple ladder top true slice (typed 0) (typed 1) (typed 2) (typed 3)
  | m8 => exact tripleProjection_triple ladder top false slice (typed 0) (typed 1) (typed 2) (typed 3)
  | m9a =>
    intro member
    obtain ⟨first,firstIn,second,secondIn,same,secondMember⟩ :=
      (verticalCylinder_spec ladder top four (typed 0) (typed 1)).mp member
    have left := pairProjection_first ladder top three firstIn secondIn
    have right := pairProjection_second ladder top three firstIn secondIn
    change env 1 = orderedObject ladder top (levels 0) (levels 1) (levels 2) first second at same
    change pairProjection ladder top true (levels 0) (levels 1) (levels 2)
      (orderedObject ladder top (levels 0) (levels 1) (levels 2) first second) = first at left
    change pairProjection ladder top false (levels 0) (levels 1) (levels 2)
      (orderedObject ladder top (levels 0) (levels 1) (levels 2) first second) = second at right
    change _ = pair0 ladder top levels _ _ ∧ _
    simpa only [same,projection,pair0,left,right] using
      (show orderedObject ladder top (levels 0) (levels 1) (levels 2) first second =
          orderedObject ladder top (levels 0) (levels 1) (levels 2) first second ∧
        CoreTypedClauses.member ladder top levels 0 second (env 0) from ⟨rfl,secondMember⟩)
  | m9b =>
    rintro ⟨same,member⟩
    exact (verticalCylinder_spec ladder top four (typed 0) (typed 1)).mpr
      ⟨env 2,typed 2,env 3,typed 3,same,member⟩
  | m10a =>
    intro member
    exact (universalColumn_spec ladder top five (typed 0) (typed 1)).mp member (env 2) (typed 2)
  | m10b =>
    intro member
    apply (universalColumn_spec ladder top five (typed 0) (typed 1)).mpr
    by_contra failed
    exact universalFailure_spec ladder top five (typed 1) (typed 0) failed member
  | m11 => exact converse_pair ladder top four (typed 0) (typed 1) (typed 2)
  | m12a =>
    intro member
    obtain ⟨point,pointIn,same⟩ := (singletonClass_spec ladder top three (typed 0)).mp member
    change env 0 = singletonObject (levels 0) point at same
    have selected : singletonPreimageObject ladder top (firstTwo levels) (singletonObject (levels 0) point) = point :=
      singletonPreimage_of_singleton ladder top two pointIn
    change env 0 = singletonObject (levels 0) (singletonPreimageObject ladder top (firstTwo levels) (env 0))
    rw [same,selected]
  | m12b =>
    intro same
    exact (singletonClass_spec ladder top three (typed 0)).mpr ⟨env 1,typed 1,same⟩
  | m13a =>
    rintro ⟨subset,member⟩
    exact (subsetRelation_pair ladder top five (typed 0) (typed 1)).mp subset (env 2) (typed 2) member
  | m13b =>
    intro implication
    apply (subsetRelation_pair ladder top five (typed 0) (typed 1)).mpr
    by_contra failed
    have counter := relativeDifferenceWitness_spec ladder top (levels := firstTwo levels) failed
    exact counter.2 (implication counter.1)

end OpenTuring.Theory.NF.FiniteAxioms.Evaluation.CoreTypedClauses
