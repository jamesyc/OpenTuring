module
public import OpenTuring.SetTheory.Supported.TypedRelationsLift

/-! Relations on typed triple codes. A triple is coded by the ordered pair
of a twice-singleton first coordinate and the ordered pair of its remaining
coordinates. Either remaining coordinate can be selected for a binary
relation with the first one. -/
@[expose] public section
namespace OpenTuring.SetTheory.Supported.Tower.TypedRelations
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.Logic.Membership
open OpenTuring.SetTheory.Order

def tripleRightSlot (third : Bool) : Fin 9 := if third then 4 else 5

def tripleProjectionFormula (third : Bool) : TypedFormula (Fin.cases (4 : Fin 6) ![3]) :=
  .ex 0 (.ex 0 (.ex 0 (.ex 1 (.ex 2 (.ex 2 (.ex 2
    (.both (singletonFormula 6 3 rfl)
      (.both (singletonFormula 3 2 rfl)
        (.both (orderedFormula 5 4 1 1 rfl rfl rfl)
          (.both (orderedFormula 2 1 7 3 rfl rfl rfl)
            (.both (orderedFormula 6 (tripleRightSlot third) 0 1 (by cases third <;> rfl) rfl rfl)
              (.member 0 8 rfl))))))))))))

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {order : DefinableGlobalWellOrder V} (ladder : ClosedLadder order) (top : Ordinal V)

noncomputable def tripleObject (levels : Fin 6 → V) (first second third : V) : V :=
  orderedObject ladder top (levels 2) (levels 3) (levels 4)
    (singletonObject (levels 1) (singletonObject (levels 0) first))
    (orderedObject ladder top (levels 0) (levels 1) (levels 2) second third)

theorem triple_mem {levels : Fin 6 → V} (slice : ProperSlice top levels) (first second third : V) :
    tripleObject ladder top levels first second third ∈ value (types ladder top) (levels 4) :=
  ordered_mem ladder top (slice.bounded 4) (slice.proper 4) _ _

theorem triple_injective {levels : Fin 6 → V} (slice : ProperSlice top levels)
    {first second third first' second' third' : V}
    (firstIn : first ∈ value (types ladder top) (levels 0))
    (secondIn : second ∈ value (types ladder top) (levels 0))
    (thirdIn : third ∈ value (types ladder top) (levels 0))
    (firstIn' : first' ∈ value (types ladder top) (levels 0))
    (secondIn' : second' ∈ value (types ladder top) (levels 0))
    (thirdIn' : third' ∈ value (types ladder top) (levels 0))
    (same : tripleObject ladder top levels first second third = tripleObject ladder top levels first' second' third') :
    first = first' ∧ second = second' ∧ third = third' := by
  have singleIn := singleton_mem ladder top (slice.bounded 1) (slice.proper 0) (slice.increases 0) firstIn
  have singleIn' := singleton_mem ladder top (slice.bounded 1) (slice.proper 0) (slice.increases 0) firstIn'
  have doubleIn := singleton_mem ladder top (slice.bounded 2) (slice.proper 1) (slice.increases 1) singleIn
  have doubleIn' := singleton_mem ladder top (slice.bounded 2) (slice.proper 1) (slice.increases 1) singleIn'
  have tailIn := ordered_mem ladder top (lower := levels 0) (middle := levels 1) (slice.bounded 2) (slice.proper 2) second third
  have tailIn' := ordered_mem ladder top (lower := levels 0) (middle := levels 1) (slice.bounded 2) (slice.proper 2) second' third'
  have halves := ordered_injective ladder top (slice.bounded 4) (slice.proper 2) (slice.increases 2) (slice.increases 3)
    doubleIn tailIn doubleIn' tailIn' same
  exact ⟨singletonObject_injective (singletonObject_injective halves.1),
    ordered_injective ladder top (slice.bounded 2) (slice.proper 0) (slice.increases 0) (slice.increases 1)
      secondIn thirdIn secondIn' thirdIn' halves.2⟩

noncomputable def tripleProjectionObject (third : Bool) (levels : Fin 6 → V) (argument : V) : V :=
  formulaObject ladder top levels 4 (tripleProjectionFormula third) ![argument]

theorem tripleProjection_mem (third : Bool) {levels : Fin 6 → V} (slice : ProperSlice top levels) (argument : V) :
    tripleProjectionObject ladder top third levels argument ∈ value (types ladder top) (levels 5) :=
  formulaObject_mem ladder top levels 4 (tripleProjectionFormula third) ![argument] (slice.bounded 5) (slice.proper 5)

theorem tripleProjection_spec (third : Bool) {levels : Fin 6 → V} (slice : ProperSlice top levels)
    {argument point : V} (argumentIn : argument ∈ value (types ladder top) (levels 3))
    (pointIn : point ∈ value (types ladder top) (levels 4)) :
    point ∈ objectExtension (pool ladder top) (books ladder top) (decoders ladder top)
      (tripleProjectionObject ladder top third levels argument) (levels 4) ↔
        ∃ first ∈ value (types ladder top) (levels 0),
        ∃ second ∈ value (types ladder top) (levels 0),
        ∃ last ∈ value (types ladder top) (levels 0),
          point = tripleObject ladder top levels first second last ∧
          orderedObject ladder top (levels 0) (levels 1) (levels 2) first (if third then last else second) ∈
            objectExtension (pool ladder top) (books ladder top) (decoders ladder top) argument (levels 2) := by
  have spec := formulaObject_spec ladder top levels slice.bounded slice.proper slice.increases
    4 (tripleProjectionFormula third) ![argument] (by intro i; rw [Fin.fin_one_eq_zero i]; exact argumentIn) point
  simp only [show (4 : Fin 5).castSucc = (4 : Fin 6) from rfl] at spec
  rw [tripleProjectionObject,spec]
  simp only [pointIn,true_and]
  change (∃ first, first ∈ typeAt (pool ladder top) (types ladder top) (levels 0) ∧
    ∃ second, second ∈ typeAt (pool ladder top) (types ladder top) (levels 0) ∧
    ∃ last, last ∈ typeAt (pool ladder top) (types ladder top) (levels 0) ∧
    ∃ single, single ∈ typeAt (pool ladder top) (types ladder top) (levels 1) ∧
    ∃ double, double ∈ typeAt (pool ladder top) (types ladder top) (levels 2) ∧
    ∃ tail, tail ∈ typeAt (pool ladder top) (types ladder top) (levels 2) ∧
    ∃ projected, projected ∈ typeAt (pool ladder top) (types ladder top) (levels 2) ∧
      (singletonFormula (height := 6) (sorts := ![2,2,2,1,0,0,0,4,3]) 6 3 rfl).Holds
        (pool ladder top) (types ladder top) (books ladder top) (decoders ladder top)
        levels ![projected,tail,double,single,last,second,first,point,argument] ∧
      (singletonFormula (height := 6) (sorts := ![2,2,2,1,0,0,0,4,3]) 3 2 rfl).Holds
        (pool ladder top) (types ladder top) (books ladder top) (decoders ladder top)
        levels ![projected,tail,double,single,last,second,first,point,argument] ∧
      (orderedFormula (height := 6) (sorts := ![2,2,2,1,0,0,0,4,3]) 5 4 1 1 rfl rfl rfl).Holds
        (pool ladder top) (types ladder top) (books ladder top) (decoders ladder top)
        levels ![projected,tail,double,single,last,second,first,point,argument] ∧
      (orderedFormula (height := 6) (sorts := ![2,2,2,1,0,0,0,4,3]) 2 1 7 3 rfl rfl rfl).Holds
        (pool ladder top) (types ladder top) (books ladder top) (decoders ladder top)
        levels ![projected,tail,double,single,last,second,first,point,argument] ∧
      (orderedFormula (height := 6) (sorts := ![2,2,2,1,0,0,0,4,3]) 6 (tripleRightSlot third) 0 1
        (by cases third <;> rfl) rfl rfl).Holds
        (pool ladder top) (types ladder top) (books ladder top) (decoders ladder top)
        levels ![projected,tail,double,single,last,second,first,point,argument] ∧
      projected ∈ objectExtension (pool ladder top) (books ladder top) (decoders ladder top) argument (levels 2)) ↔ _
  rw [typeAt_proper (slice.proper 0),typeAt_proper (slice.proper 1),typeAt_proper (slice.proper 2)]
  apply exists_congr
  intro first
  apply and_congr_right
  intro firstIn
  apply exists_congr
  intro second
  apply and_congr_right
  intro secondIn
  apply exists_congr
  intro last
  apply and_congr_right
  intro lastIn
  have readback (single double tail projected : V)
      (singleIn : single ∈ value (types ladder top) (levels 1))
      (doubleIn : double ∈ value (types ladder top) (levels 2))
      (tailIn : tail ∈ value (types ladder top) (levels 2))
      (projectedIn : projected ∈ value (types ladder top) (levels 2)) := by
    let initial := (((((TypedEnvironment.empty ladder top levels).cons argumentIn).cons pointIn).cons firstIn).cons secondIn).cons lastIn
    let typed := (((initial.cons singleIn).cons doubleIn).cons tailIn).cons projectedIn
    exact and_congr (singletonFormula_slice ladder top (length := 4) (sorts := ![2,2,2,1,0,0,0,4,3]) 6 3 rfl slice typed)
      (and_congr (singletonFormula_slice ladder top (length := 4) (sorts := ![2,2,2,1,0,0,0,4,3]) 3 2 rfl slice typed)
        (and_congr (orderedFormula_slice ladder top (length := 4) (sorts := ![2,2,2,1,0,0,0,4,3]) 5 4 1 1 rfl rfl rfl slice typed)
          (and_congr (orderedFormula_slice ladder top (length := 4) (sorts := ![2,2,2,1,0,0,0,4,3]) 2 1 7 3 rfl rfl rfl slice typed)
            (and_congr (orderedFormula_slice ladder top (length := 4) (sorts := ![2,2,2,1,0,0,0,4,3])
              6 (tripleRightSlot third) 0 1 (by cases third <;> rfl) rfl rfl slice typed)
              (Iff.rfl (a := projected ∈ objectExtension (pool ladder top) (books ladder top) (decoders ladder top) argument (levels 2)))))))
  constructor
  · rintro ⟨single,singleIn,double,doubleIn,tail,tailIn,projected,projectedIn,holds⟩
    obtain ⟨singleEq,doubleEq,tailEq,pointEq,projectedEq,member⟩ :=
      (readback single double tail projected singleIn doubleIn tailIn projectedIn).mp holds
    change single = singletonObject (levels 0) first at singleEq
    change double = singletonObject (levels 1) single at doubleEq
    change tail = orderedObject ladder top (levels 0) (levels 1) (levels 2) second last at tailEq
    change point = orderedObject ladder top (levels 2) (levels 3) (levels 4) double tail at pointEq
    have projectedEq' : projected = orderedObject ladder top (levels 0) (levels 1) (levels 2) first
        (if third then last else second) := by cases third <;> exact projectedEq
    exact ⟨by simpa only [tripleObject,singleEq,doubleEq,tailEq] using pointEq,projectedEq' ▸ member⟩
  · rintro ⟨pointEq,member⟩
    have singleIn := singleton_mem ladder top (slice.bounded 1) (slice.proper 0) (slice.increases 0) firstIn
    have doubleIn := singleton_mem ladder top (slice.bounded 2) (slice.proper 1) (slice.increases 1) singleIn
    have tailIn := ordered_mem ladder top (lower := levels 0) (middle := levels 1)
      (slice.bounded 2) (slice.proper 2) second last
    have projectedIn := ordered_mem ladder top (lower := levels 0) (middle := levels 1)
      (slice.bounded 2) (slice.proper 2) first (if third then last else second)
    refine ⟨_,singleIn,_,doubleIn,_,tailIn,_,projectedIn,
      (readback _ _ _ _ singleIn doubleIn tailIn projectedIn).mpr ⟨rfl,rfl,rfl,pointEq,?_,member⟩⟩
    cases third <;> rfl

end OpenTuring.SetTheory.Supported.Tower.TypedRelations
