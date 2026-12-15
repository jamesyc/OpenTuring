module
public import OpenTuring.SetTheory.Supported.TypedRelationsWitnesses
public import OpenTuring.SetTheory.Supported.TypedRelationsSlices

/-! Concrete witnesses for distinct objects, failure of inclusion, and
inversion of a singleton. The first two conditions provide their witnesses
by ordinary logic and the tower's typed extensionality theorem. -/
@[expose] public section
namespace OpenTuring.SetTheory.Supported.Tower.TypedRelations
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.Logic.Membership
open OpenTuring.SetTheory.Order

def differenceWitnessFormula : TypedFormula (Fin.cases (0 : Fin 2) ![1,1]) :=
  .implies (equivalent (.member 0 1 rfl) (.member 0 2 rfl)) .falsity

def relativeDifferenceWitnessFormula : TypedFormula (Fin.cases (0 : Fin 2) ![1,1]) :=
  .both (.member 0 1 rfl) (.implies (.member 0 2 rfl) .falsity)

def singletonPreimageFormula : TypedFormula (Fin.cases (0 : Fin 2) ![1]) :=
  singletonFormula 0 1 rfl

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {order : DefinableGlobalWellOrder V} (ladder : ClosedLadder order) (top : Ordinal V)

noncomputable def differenceWitness (levels : Fin 2 → V) (first second : V) : V :=
  formulaWitness ladder top levels 0 differenceWitnessFormula ![first,second]

noncomputable def relativeDifferenceWitness (levels : Fin 2 → V) (first second : V) : V :=
  formulaWitness ladder top levels 0 relativeDifferenceWitnessFormula ![first,second]

noncomputable def singletonPreimageObject (levels : Fin 2 → V) (argument : V) : V :=
  formulaWitness ladder top levels 0 singletonPreimageFormula ![argument]

theorem differenceWitness_mem {levels : Fin 2 → V} (slice : ProperSlice top levels) (first second : V) :
    differenceWitness ladder top levels first second ∈ value (types ladder top) (levels 0) :=
  formulaWitness_mem ladder top levels 0 differenceWitnessFormula ![first,second] (slice.bounded 0) (slice.proper 0)

theorem relativeDifferenceWitness_mem {levels : Fin 2 → V} (slice : ProperSlice top levels) (first second : V) :
    relativeDifferenceWitness ladder top levels first second ∈ value (types ladder top) (levels 0) :=
  formulaWitness_mem ladder top levels 0 relativeDifferenceWitnessFormula ![first,second] (slice.bounded 0) (slice.proper 0)

theorem singletonPreimage_mem {levels : Fin 2 → V} (slice : ProperSlice top levels) (argument : V) :
    singletonPreimageObject ladder top levels argument ∈ value (types ladder top) (levels 0) :=
  formulaWitness_mem ladder top levels 0 singletonPreimageFormula ![argument] (slice.bounded 0) (slice.proper 0)

theorem differenceWitnessFormula_iff (levels : Fin 2 → V) (point first second : V) :
    differenceWitnessFormula.Holds (pool ladder top) (types ladder top) (books ladder top)
      (decoders ladder top) levels ![point,first,second] ↔
        ¬(point ∈ objectExtension (pool ladder top) (books ladder top) (decoders ladder top) first (levels 0) ↔
          point ∈ objectExtension (pool ladder top) (books ladder top) (decoders ladder top) second (levels 0)) := by
  change (¬((_ → _) ∧ (_ → _))) ↔ ¬(_ ↔ _)
  exact not_congr iff_def.symm

theorem relativeDifferenceWitnessFormula_iff (levels : Fin 2 → V) (point first second : V) :
    relativeDifferenceWitnessFormula.Holds (pool ladder top) (types ladder top) (books ladder top)
      (decoders ladder top) levels ![point,first,second] ↔
        point ∈ objectExtension (pool ladder top) (books ladder top) (decoders ladder top) first (levels 0) ∧
          point ∉ objectExtension (pool ladder top) (books ladder top) (decoders ladder top) second (levels 0) := Iff.rfl

theorem differenceWitness_spec {levels : Fin 2 → V} (slice : ProperSlice top levels)
    {first second : V} (firstIn : first ∈ value (types ladder top) (levels 1))
    (secondIn : second ∈ value (types ladder top) (levels 1)) (different : first ≠ second) :
    ¬(differenceWitness ladder top levels first second ∈
        objectExtension (pool ladder top) (books ladder top) (decoders ladder top) first (levels 0) ↔
      differenceWitness ladder top levels first second ∈
        objectExtension (pool ladder top) (books ladder top) (decoders ladder top) second (levels 0)) := by
  have witness : ∃ point ∈ value (types ladder top) (levels 0),
      differenceWitnessFormula.Holds (pool ladder top) (types ladder top) (books ladder top)
        (decoders ladder top) levels ![point,first,second] := by
    classical
    by_contra none
    apply different
    apply extensionality_on ladder top (slice.bounded 1) (slice.proper 1) (slice.increases 0) (slice.proper 0) firstIn secondIn
    intro point pointIn
    by_contra distinctMembership
    exact none ⟨point,pointIn,(differenceWitnessFormula_iff ladder top levels point first second).mpr distinctMembership⟩
  exact (differenceWitnessFormula_iff ladder top levels _ first second).mp
    (formulaWitness_spec ladder top levels 0 differenceWitnessFormula ![first,second] witness)

theorem relativeDifferenceWitness_spec {levels : Fin 2 → V}
    {first second : V}
    (failed : ¬∀ point, point ∈ value (types ladder top) (levels 0) →
      point ∈ objectExtension (pool ladder top) (books ladder top) (decoders ladder top) first (levels 0) →
        point ∈ objectExtension (pool ladder top) (books ladder top) (decoders ladder top) second (levels 0)) :
    relativeDifferenceWitness ladder top levels first second ∈
        objectExtension (pool ladder top) (books ladder top) (decoders ladder top) first (levels 0) ∧
      relativeDifferenceWitness ladder top levels first second ∉
        objectExtension (pool ladder top) (books ladder top) (decoders ladder top) second (levels 0) := by
  have witness : ∃ point ∈ value (types ladder top) (levels 0),
      relativeDifferenceWitnessFormula.Holds (pool ladder top) (types ladder top) (books ladder top)
        (decoders ladder top) levels ![point,first,second] := by
    classical
    by_contra none
    apply failed
    intro point pointIn member
    by_contra absent
    exact none ⟨point,pointIn,(relativeDifferenceWitnessFormula_iff ladder top levels point first second).mpr ⟨member,absent⟩⟩
  exact (relativeDifferenceWitnessFormula_iff ladder top levels _ first second).mp
    (formulaWitness_spec ladder top levels 0 relativeDifferenceWitnessFormula ![first,second] witness)

theorem singletonPreimage_of_singleton {levels : Fin 2 → V} (slice : ProperSlice top levels)
    {point : V} (pointIn : point ∈ value (types ladder top) (levels 0)) :
    singletonPreimageObject ladder top levels (singletonObject (levels 0) point) = point := by
  have argumentIn := singleton_mem ladder top (slice.bounded 1) (slice.proper 0) (slice.increases 0) pointIn
  have witness : ∃ x ∈ value (types ladder top) (levels 0),
      singletonPreimageFormula.Holds (pool ladder top) (types ladder top) (books ladder top)
        (decoders ladder top) levels ![x,singletonObject (levels 0) point] := by
    refine ⟨point,pointIn,?_⟩
    exact (singletonFormula_slice ladder top (length := 0) (sorts := ![0,1]) 0 1 rfl slice
      (((TypedEnvironment.empty ladder top levels).cons argumentIn).cons pointIn)).mpr rfl
  have selectedIn := singletonPreimage_mem ladder top slice (singletonObject (levels 0) point)
  have holds := formulaWitness_spec ladder top levels 0 singletonPreimageFormula ![singletonObject (levels 0) point] witness
  have same := (singletonFormula_slice ladder top (length := 0) (sorts := ![0,1]) 0 1 rfl slice
    (((TypedEnvironment.empty ladder top levels).cons argumentIn).cons selectedIn)).mp holds
  exact (singletonObject_injective same).symm

end OpenTuring.SetTheory.Supported.Tower.TypedRelations
