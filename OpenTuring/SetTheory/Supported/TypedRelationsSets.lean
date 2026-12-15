module
public import OpenTuring.SetTheory.Supported.TypedRelationsSlices

/-! Concrete singleton classes, singleton images, vertical cylinders and
the typed subset relation. Each object is obtained from a fixed sorted
formula, with its full extension characterized in the actual tower. -/
@[expose] public section
namespace OpenTuring.SetTheory.Supported.Tower.TypedRelations
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.Logic.Membership
open OpenTuring.SetTheory.Order

def singletonClassFormula : TypedFormula (Fin.cases (1 : Fin 3) ![]) :=
  .ex 0 (singletonFormula 0 1 rfl)

def singletonImageFormula : TypedFormula (Fin.cases (1 : Fin 3) ![1]) :=
  .ex 0 (.both (.member 0 2 rfl) (singletonFormula 0 1 rfl))

def verticalCylinderFormula : TypedFormula (Fin.cases (2 : Fin 4) ![1]) :=
  .ex 0 (.ex 0 (.both (orderedFormula 1 0 2 1 rfl rfl rfl) (.member 0 3 rfl)))

def subsetRelationFormula : TypedFormula (Fin.cases (3 : Fin 5) ![]) :=
  .ex 1 (.ex 1 (.both (orderedFormula 1 0 2 2 rfl rfl rfl)
    (.all 0 (.implies (.member 0 2 rfl) (.member 0 1 rfl)))))

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {order : DefinableGlobalWellOrder V} (ladder : ClosedLadder order) (top : Ordinal V)

noncomputable def singletonClassObject (levels : Fin 3 → V) : V :=
  formulaObject ladder top levels 1 singletonClassFormula ![]

noncomputable def singletonImageObject (levels : Fin 3 → V) (argument : V) : V :=
  formulaObject ladder top levels 1 singletonImageFormula ![argument]

noncomputable def verticalCylinderObject (levels : Fin 4 → V) (argument : V) : V :=
  formulaObject ladder top levels 2 verticalCylinderFormula ![argument]

noncomputable def subsetRelationObject (levels : Fin 5 → V) : V :=
  formulaObject ladder top levels 3 subsetRelationFormula ![]

theorem singletonClass_mem {levels : Fin 3 → V} (slice : ProperSlice top levels) :
    singletonClassObject ladder top levels ∈ value (types ladder top) (levels 2) :=
  formulaObject_mem ladder top levels 1 singletonClassFormula ![] (slice.bounded 2) (slice.proper 2)

theorem singletonImage_mem {levels : Fin 3 → V} (slice : ProperSlice top levels) (argument : V) :
    singletonImageObject ladder top levels argument ∈ value (types ladder top) (levels 2) :=
  formulaObject_mem ladder top levels 1 singletonImageFormula ![argument] (slice.bounded 2) (slice.proper 2)

theorem verticalCylinder_mem {levels : Fin 4 → V} (slice : ProperSlice top levels) (argument : V) :
    verticalCylinderObject ladder top levels argument ∈ value (types ladder top) (levels 3) :=
  formulaObject_mem ladder top levels 2 verticalCylinderFormula ![argument] (slice.bounded 3) (slice.proper 3)

theorem subsetRelation_mem {levels : Fin 5 → V} (slice : ProperSlice top levels) :
    subsetRelationObject ladder top levels ∈ value (types ladder top) (levels 4) :=
  formulaObject_mem ladder top levels 3 subsetRelationFormula ![] (slice.bounded 4) (slice.proper 4)

theorem singletonClass_spec {levels : Fin 3 → V} (slice : ProperSlice top levels)
    {point : V} (pointIn : point ∈ value (types ladder top) (levels 1)) :
    point ∈ objectExtension (pool ladder top) (books ladder top) (decoders ladder top)
      (singletonClassObject ladder top levels) (levels 1) ↔
        ∃ object ∈ value (types ladder top) (levels 0), point = singletonObject (levels 0) object := by
  have spec := formulaObject_spec ladder top levels slice.bounded slice.proper slice.increases
    1 singletonClassFormula ![] (by intro i; exact Fin.elim0 i) point
  simp only [show (1 : Fin 2).castSucc = (1 : Fin 3) from rfl] at spec
  rw [singletonClassObject,spec]
  simp only [pointIn,true_and]
  change (∃ object, object ∈ typeAt (pool ladder top) (types ladder top) (levels 0) ∧
    (singletonFormula (height := 3) (sorts := ![0,1]) 0 1 rfl).Holds
      (pool ladder top) (types ladder top) (books ladder top) (decoders ladder top) levels ![object,point]) ↔ _
  rw [typeAt_proper (slice.proper 0)]
  apply exists_congr
  intro object
  apply and_congr_right
  intro inside
  exact singletonFormula_slice ladder top (length := 1) (sorts := ![0,1]) 0 1 rfl slice
    (((TypedEnvironment.empty ladder top levels).cons pointIn).cons inside)

theorem singletonImage_spec {levels : Fin 3 → V} (slice : ProperSlice top levels)
    {argument point : V} (argumentIn : argument ∈ value (types ladder top) (levels 1))
    (pointIn : point ∈ value (types ladder top) (levels 1)) :
    point ∈ objectExtension (pool ladder top) (books ladder top) (decoders ladder top)
      (singletonImageObject ladder top levels argument) (levels 1) ↔
        ∃ object ∈ value (types ladder top) (levels 0),
          object ∈ objectExtension (pool ladder top) (books ladder top) (decoders ladder top) argument (levels 0) ∧
            point = singletonObject (levels 0) object := by
  have spec := formulaObject_spec ladder top levels slice.bounded slice.proper slice.increases
    1 singletonImageFormula ![argument] (by intro i; rw [Fin.fin_one_eq_zero i]; exact argumentIn) point
  simp only [show (1 : Fin 2).castSucc = (1 : Fin 3) from rfl] at spec
  rw [singletonImageObject,spec]
  simp only [pointIn,true_and]
  change (∃ object, object ∈ typeAt (pool ladder top) (types ladder top) (levels 0) ∧
    (object ∈ objectExtension (pool ladder top) (books ladder top) (decoders ladder top) argument (levels 0) ∧
    (singletonFormula (height := 3) (sorts := ![0,1,1]) 0 1 rfl).Holds
      (pool ladder top) (types ladder top) (books ladder top) (decoders ladder top) levels ![object,point,argument])) ↔ _
  rw [typeAt_proper (slice.proper 0)]
  apply exists_congr
  intro object
  apply and_congr_right
  intro inside
  exact and_congr Iff.rfl (singletonFormula_slice ladder top (length := 1) (sorts := ![0,1,1]) 0 1 rfl slice
    ((((TypedEnvironment.empty ladder top levels).cons argumentIn).cons pointIn).cons inside))

theorem verticalCylinder_spec {levels : Fin 4 → V} (slice : ProperSlice top levels)
    {argument point : V} (argumentIn : argument ∈ value (types ladder top) (levels 1))
    (pointIn : point ∈ value (types ladder top) (levels 2)) :
    point ∈ objectExtension (pool ladder top) (books ladder top) (decoders ladder top)
      (verticalCylinderObject ladder top levels argument) (levels 2) ↔
        ∃ first ∈ value (types ladder top) (levels 0), ∃ second ∈ value (types ladder top) (levels 0),
          point = orderedObject ladder top (levels 0) (levels 1) (levels 2) first second ∧
            second ∈ objectExtension (pool ladder top) (books ladder top) (decoders ladder top) argument (levels 0) := by
  have spec := formulaObject_spec ladder top levels slice.bounded slice.proper slice.increases
    2 verticalCylinderFormula ![argument] (by intro i; rw [Fin.fin_one_eq_zero i]; exact argumentIn) point
  simp only [show (2 : Fin 3).castSucc = (2 : Fin 4) from rfl] at spec
  rw [verticalCylinderObject,spec]
  simp only [pointIn,true_and]
  change (∃ first, first ∈ typeAt (pool ladder top) (types ladder top) (levels 0) ∧
    ∃ second, second ∈ typeAt (pool ladder top) (types ladder top) (levels 0) ∧
      (orderedFormula (height := 4) (sorts := ![0,0,2,1]) 1 0 2 1 rfl rfl rfl).Holds
        (pool ladder top) (types ladder top) (books ladder top) (decoders ladder top) levels ![second,first,point,argument] ∧
      second ∈ objectExtension (pool ladder top) (books ladder top) (decoders ladder top) argument (levels 0)) ↔ _
  rw [typeAt_proper (slice.proper 0)]
  apply exists_congr
  intro first
  apply and_congr_right
  intro firstIn
  apply exists_congr
  intro second
  apply and_congr_right
  intro secondIn
  exact and_congr (orderedFormula_slice ladder top (length := 2) (sorts := ![0,0,2,1]) 1 0 2 1 rfl rfl rfl slice
    (((((TypedEnvironment.empty ladder top levels).cons argumentIn).cons pointIn).cons firstIn).cons secondIn)) Iff.rfl

theorem subsetRelation_spec {levels : Fin 5 → V} (slice : ProperSlice top levels)
    {point : V} (pointIn : point ∈ value (types ladder top) (levels 3)) :
    point ∈ objectExtension (pool ladder top) (books ladder top) (decoders ladder top)
      (subsetRelationObject ladder top levels) (levels 3) ↔
        ∃ first ∈ value (types ladder top) (levels 1), ∃ second ∈ value (types ladder top) (levels 1),
          point = orderedObject ladder top (levels 1) (levels 2) (levels 3) first second ∧
            ∀ object, object ∈ value (types ladder top) (levels 0) →
              object ∈ objectExtension (pool ladder top) (books ladder top) (decoders ladder top) first (levels 0) →
                object ∈ objectExtension (pool ladder top) (books ladder top) (decoders ladder top) second (levels 0) := by
  have spec := formulaObject_spec ladder top levels slice.bounded slice.proper slice.increases
    3 subsetRelationFormula ![] (by intro i; exact Fin.elim0 i) point
  simp only [show (3 : Fin 4).castSucc = (3 : Fin 5) from rfl] at spec
  rw [subsetRelationObject,spec]
  simp only [pointIn,true_and]
  change (∃ first, first ∈ typeAt (pool ladder top) (types ladder top) (levels 1) ∧
    ∃ second, second ∈ typeAt (pool ladder top) (types ladder top) (levels 1) ∧
      (orderedFormula (height := 5) (sorts := ![1,1,3]) 1 0 2 2 rfl rfl rfl).Holds
        (pool ladder top) (types ladder top) (books ladder top) (decoders ladder top) levels ![second,first,point] ∧
      ∀ object, object ∈ typeAt (pool ladder top) (types ladder top) (levels 0) →
        object ∈ objectExtension (pool ladder top) (books ladder top) (decoders ladder top) first (levels 0) →
          object ∈ objectExtension (pool ladder top) (books ladder top) (decoders ladder top) second (levels 0)) ↔ _
  rw [typeAt_proper (slice.proper 1),typeAt_proper (slice.proper 0)]
  apply exists_congr
  intro first
  apply and_congr_right
  intro firstIn
  apply exists_congr
  intro second
  apply and_congr_right
  intro secondIn
  exact and_congr (orderedFormula_slice ladder top (length := 3) (sorts := ![1,1,3]) 1 0 2 2 rfl rfl rfl slice
    ((((TypedEnvironment.empty ladder top levels).cons pointIn).cons firstIn).cons secondIn)) Iff.rfl

end OpenTuring.SetTheory.Supported.Tower.TypedRelations
