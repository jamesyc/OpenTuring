module
public import OpenTuring.SetTheory.Supported.TypedRelationsWitnessOperations
public import OpenTuring.SetTheory.Supported.TypedRelationsTransforms

/-! An actual bounded witness to failure of a universal relation column. -/
@[expose] public section
namespace OpenTuring.SetTheory.Supported.Tower.TypedRelations
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.Logic.Membership
open OpenTuring.SetTheory.Order

def universalFailureFormula : TypedFormula (Fin.cases (1 : Fin 5) ![0,4]) :=
  .ex 1 (.ex 3
    (.both (singletonFormula 3 1 rfl)
      (.both (orderedFormula 2 1 0 2 rfl rfl rfl) (.implies (.member 0 4 rfl) .falsity))))

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {order : DefinableGlobalWellOrder V} (ladder : ClosedLadder order) (top : Ordinal V)

noncomputable def universalFailureWitness (levels : Fin 5 → V) (point argument : V) : V :=
  formulaWitness ladder top levels 1 universalFailureFormula ![point,argument]

theorem universalFailure_mem {levels : Fin 5 → V} (slice : ProperSlice top levels) (point argument : V) :
    universalFailureWitness ladder top levels point argument ∈ value (types ladder top) (levels 1) :=
  formulaWitness_mem ladder top levels 1 universalFailureFormula ![point,argument] (slice.bounded 1) (slice.proper 1)

theorem universalFailureFormula_iff {levels : Fin 5 → V} (slice : ProperSlice top levels)
    {point argument object : V} (pointIn : point ∈ value (types ladder top) (levels 0))
    (argumentIn : argument ∈ value (types ladder top) (levels 4))
    (objectIn : object ∈ value (types ladder top) (levels 1)) :
    universalFailureFormula.Holds (pool ladder top) (types ladder top) (books ladder top)
      (decoders ladder top) levels ![object,point,argument] ↔
        orderedObject ladder top (levels 1) (levels 2) (levels 3) object (singletonObject (levels 0) point) ∉
          objectExtension (pool ladder top) (books ladder top) (decoders ladder top) argument (levels 3) := by
  change (∃ single, single ∈ typeAt (pool ladder top) (types ladder top) (levels 1) ∧
    ∃ pair, pair ∈ typeAt (pool ladder top) (types ladder top) (levels 3) ∧
      (singletonFormula (height := 5) (sorts := ![3,1,1,0,4]) 3 1 rfl).Holds
        (pool ladder top) (types ladder top) (books ladder top) (decoders ladder top) levels ![pair,single,object,point,argument] ∧
      (orderedFormula (height := 5) (sorts := ![3,1,1,0,4]) 2 1 0 2 rfl rfl rfl).Holds
        (pool ladder top) (types ladder top) (books ladder top) (decoders ladder top) levels ![pair,single,object,point,argument] ∧
      pair ∉ objectExtension (pool ladder top) (books ladder top) (decoders ladder top) argument (levels 3)) ↔ _
  rw [typeAt_proper (slice.proper 1),typeAt_proper (slice.proper 3)]
  have readback (single pair : V) (singleIn : single ∈ value (types ladder top) (levels 1))
      (pairIn : pair ∈ value (types ladder top) (levels 3)) :=
    and_congr (singletonFormula_slice ladder top (length := 3) (sorts := ![3,1,1,0,4]) 3 1 rfl slice
      ((((((TypedEnvironment.empty ladder top levels).cons argumentIn).cons pointIn).cons objectIn).cons singleIn).cons pairIn))
      (and_congr (orderedFormula_slice ladder top (length := 3) (sorts := ![3,1,1,0,4]) 2 1 0 2 rfl rfl rfl slice
        ((((((TypedEnvironment.empty ladder top levels).cons argumentIn).cons pointIn).cons objectIn).cons singleIn).cons pairIn))
        (Iff.rfl (a := pair ∉ objectExtension (pool ladder top) (books ladder top) (decoders ladder top) argument (levels 3))))
  constructor
  · rintro ⟨single,singleIn,pair,pairIn,holds⟩
    obtain ⟨singleEq,pairEq,absent⟩ := (readback single pair singleIn pairIn).mp holds
    change single = singletonObject (levels 0) point at singleEq
    change pair = orderedObject ladder top (levels 1) (levels 2) (levels 3) object single at pairEq
    simpa only [singleEq,pairEq] using absent
  · intro absent
    have singleIn := singleton_mem ladder top (slice.bounded 1) (slice.proper 0) (slice.increases 0) pointIn
    have pairIn := ordered_mem ladder top (lower := levels 1) (middle := levels 2)
      (slice.bounded 3) (slice.proper 3) object (singletonObject (levels 0) point)
    exact ⟨_,singleIn,_,pairIn,(readback _ _ singleIn pairIn).mpr ⟨rfl,rfl,absent⟩⟩

theorem universalFailure_spec {levels : Fin 5 → V} (slice : ProperSlice top levels)
    {point argument : V} (pointIn : point ∈ value (types ladder top) (levels 0))
    (argumentIn : argument ∈ value (types ladder top) (levels 4))
    (failed : ¬∀ object, object ∈ value (types ladder top) (levels 1) →
      orderedObject ladder top (levels 1) (levels 2) (levels 3) object (singletonObject (levels 0) point) ∈
        objectExtension (pool ladder top) (books ladder top) (decoders ladder top) argument (levels 3)) :
    orderedObject ladder top (levels 1) (levels 2) (levels 3)
      (universalFailureWitness ladder top levels point argument) (singletonObject (levels 0) point) ∉
        objectExtension (pool ladder top) (books ladder top) (decoders ladder top) argument (levels 3) := by
  have witness : ∃ object ∈ value (types ladder top) (levels 1),
      universalFailureFormula.Holds (pool ladder top) (types ladder top) (books ladder top)
        (decoders ladder top) levels ![object,point,argument] := by
    classical
    by_contra none
    apply failed
    intro object objectIn
    by_contra absent
    exact none ⟨object,objectIn,(universalFailureFormula_iff ladder top slice pointIn argumentIn objectIn).mpr absent⟩
  exact (universalFailureFormula_iff ladder top slice pointIn argumentIn (universalFailure_mem ladder top slice point argument)).mp
    (formulaWitness_spec ladder top levels 1 universalFailureFormula ![point,argument] witness)

end OpenTuring.SetTheory.Supported.Tower.TypedRelations
