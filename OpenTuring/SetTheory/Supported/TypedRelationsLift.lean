module
public import OpenTuring.SetTheory.Supported.TypedRelationsTransforms

/-! Singleton lifting of a typed binary relation. The construction is
canonical on all elements of the output domain and, on ordered pairs of
singletons, has exactly the membership of the original relation. -/
@[expose] public section
namespace OpenTuring.SetTheory.Supported.Tower.TypedRelations
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.Logic.Membership
open OpenTuring.SetTheory.Order

def singletonLiftFormula : TypedFormula (Fin.cases (3 : Fin 5) ![3]) :=
  .ex 0 (.ex 0 (.ex 1 (.ex 1 (.ex 2
    (.both (singletonFormula 4 2 rfl)
      (.both (singletonFormula 3 1 rfl)
        (.both (orderedFormula 4 3 0 1 rfl rfl rfl)
          (.both (orderedFormula 2 1 5 2 rfl rfl rfl) (.member 0 6 rfl)))))))))

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {order : DefinableGlobalWellOrder V} (ladder : ClosedLadder order) (top : Ordinal V)

noncomputable def singletonLiftObject (levels : Fin 5 → V) (argument : V) : V :=
  formulaObject ladder top levels 3 singletonLiftFormula ![argument]

theorem singletonLift_mem {levels : Fin 5 → V} (slice : ProperSlice top levels) (argument : V) :
    singletonLiftObject ladder top levels argument ∈ value (types ladder top) (levels 4) :=
  formulaObject_mem ladder top levels 3 singletonLiftFormula ![argument] (slice.bounded 4) (slice.proper 4)

theorem singletonLift_spec {levels : Fin 5 → V} (slice : ProperSlice top levels)
    {argument point : V} (argumentIn : argument ∈ value (types ladder top) (levels 3))
    (pointIn : point ∈ value (types ladder top) (levels 3)) :
    point ∈ objectExtension (pool ladder top) (books ladder top) (decoders ladder top)
      (singletonLiftObject ladder top levels argument) (levels 3) ↔
        ∃ first ∈ value (types ladder top) (levels 0), ∃ second ∈ value (types ladder top) (levels 0),
          point = orderedObject ladder top (levels 1) (levels 2) (levels 3)
            (singletonObject (levels 0) first) (singletonObject (levels 0) second) ∧
          orderedObject ladder top (levels 0) (levels 1) (levels 2) first second ∈
            objectExtension (pool ladder top) (books ladder top) (decoders ladder top) argument (levels 2) := by
  have spec := formulaObject_spec ladder top levels slice.bounded slice.proper slice.increases
    3 singletonLiftFormula ![argument] (by intro i; rw [Fin.fin_one_eq_zero i]; exact argumentIn) point
  simp only [show (3 : Fin 4).castSucc = (3 : Fin 5) from rfl] at spec
  rw [singletonLiftObject,spec]
  simp only [pointIn,true_and]
  change (∃ first, first ∈ typeAt (pool ladder top) (types ladder top) (levels 0) ∧
    ∃ second, second ∈ typeAt (pool ladder top) (types ladder top) (levels 0) ∧
    ∃ firstSingle, firstSingle ∈ typeAt (pool ladder top) (types ladder top) (levels 1) ∧
    ∃ secondSingle, secondSingle ∈ typeAt (pool ladder top) (types ladder top) (levels 1) ∧
    ∃ base, base ∈ typeAt (pool ladder top) (types ladder top) (levels 2) ∧
      (singletonFormula (height := 5) (sorts := ![2,1,1,0,0,3,3]) 4 2 rfl).Holds
        (pool ladder top) (types ladder top) (books ladder top) (decoders ladder top)
        levels ![base,secondSingle,firstSingle,second,first,point,argument] ∧
      (singletonFormula (height := 5) (sorts := ![2,1,1,0,0,3,3]) 3 1 rfl).Holds
        (pool ladder top) (types ladder top) (books ladder top) (decoders ladder top)
        levels ![base,secondSingle,firstSingle,second,first,point,argument] ∧
      (orderedFormula (height := 5) (sorts := ![2,1,1,0,0,3,3]) 4 3 0 1 rfl rfl rfl).Holds
        (pool ladder top) (types ladder top) (books ladder top) (decoders ladder top)
        levels ![base,secondSingle,firstSingle,second,first,point,argument] ∧
      (orderedFormula (height := 5) (sorts := ![2,1,1,0,0,3,3]) 2 1 5 2 rfl rfl rfl).Holds
        (pool ladder top) (types ladder top) (books ladder top) (decoders ladder top)
        levels ![base,secondSingle,firstSingle,second,first,point,argument] ∧
      base ∈ objectExtension (pool ladder top) (books ladder top) (decoders ladder top) argument (levels 2)) ↔ _
  rw [typeAt_proper (slice.proper 0),typeAt_proper (slice.proper 1),typeAt_proper (slice.proper 2)]
  apply exists_congr
  intro first
  apply and_congr_right
  intro firstIn
  apply exists_congr
  intro second
  apply and_congr_right
  intro secondIn
  have readback (firstSingle secondSingle base : V)
      (firstSingleIn : firstSingle ∈ value (types ladder top) (levels 1))
      (secondSingleIn : secondSingle ∈ value (types ladder top) (levels 1))
      (baseIn : base ∈ value (types ladder top) (levels 2)) := by
    let initial := ((((TypedEnvironment.empty ladder top levels).cons argumentIn).cons pointIn).cons firstIn).cons secondIn
    let typed := ((initial.cons firstSingleIn).cons secondSingleIn).cons baseIn
    exact and_congr (singletonFormula_slice ladder top (length := 3) (sorts := ![2,1,1,0,0,3,3]) 4 2 rfl slice typed)
      (and_congr (singletonFormula_slice ladder top (length := 3) (sorts := ![2,1,1,0,0,3,3]) 3 1 rfl slice typed)
        (and_congr (orderedFormula_slice ladder top (length := 3) (sorts := ![2,1,1,0,0,3,3]) 4 3 0 1 rfl rfl rfl slice typed)
          (and_congr (orderedFormula_slice ladder top (length := 3) (sorts := ![2,1,1,0,0,3,3]) 2 1 5 2 rfl rfl rfl slice typed)
            (Iff.rfl (a := base ∈ objectExtension (pool ladder top) (books ladder top) (decoders ladder top) argument (levels 2))))))
  constructor
  · rintro ⟨firstSingle,firstSingleIn,secondSingle,secondSingleIn,base,baseIn,holds⟩
    obtain ⟨firstEq,secondEq,baseEq,pointEq,member⟩ :=
      (readback firstSingle secondSingle base firstSingleIn secondSingleIn baseIn).mp holds
    change firstSingle = singletonObject (levels 0) first at firstEq
    change secondSingle = singletonObject (levels 0) second at secondEq
    change point = orderedObject ladder top (levels 1) (levels 2) (levels 3) firstSingle secondSingle at pointEq
    exact ⟨by simpa only [firstEq,secondEq] using pointEq,baseEq ▸ member⟩
  · rintro ⟨pointEq,member⟩
    have firstSingleIn := singleton_mem ladder top (slice.bounded 1) (slice.proper 0) (slice.increases 0) firstIn
    have secondSingleIn := singleton_mem ladder top (slice.bounded 1) (slice.proper 0) (slice.increases 0) secondIn
    have baseIn := ordered_mem ladder top (lower := levels 0) (middle := levels 1)
      (slice.bounded 2) (slice.proper 2) first second
    exact ⟨_,firstSingleIn,_,secondSingleIn,_,baseIn,
      (readback _ _ _ firstSingleIn secondSingleIn baseIn).mpr ⟨rfl,rfl,rfl,pointEq,member⟩⟩

end OpenTuring.SetTheory.Supported.Tower.TypedRelations
