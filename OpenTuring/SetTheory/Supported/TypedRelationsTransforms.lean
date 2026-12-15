module
public import OpenTuring.SetTheory.Supported.TypedRelationsSets

/-! Converse and universal-column operations on actual typed relations.
The selected output is a concrete tower object whose full lower extension
is described below; no existence assumption is supplied by the caller. -/
@[expose] public section
namespace OpenTuring.SetTheory.Supported.Tower.TypedRelations
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.Logic.Membership
open OpenTuring.SetTheory.Order

def converseFormula : TypedFormula (Fin.cases (2 : Fin 4) ![3]) :=
  .ex 0 (.ex 0 (.ex 2
    (.both (orderedFormula 2 1 3 1 rfl rfl rfl)
      (.both (orderedFormula 1 2 0 1 rfl rfl rfl) (.member 0 4 rfl)))))

def universalColumnFormula : TypedFormula (Fin.cases (0 : Fin 5) ![4]) :=
  .all 1 (.ex 1 (.ex 3
    (.both (singletonFormula 3 1 rfl)
      (.both (orderedFormula 2 1 0 2 rfl rfl rfl) (.member 0 4 rfl)))))

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {order : DefinableGlobalWellOrder V} (ladder : ClosedLadder order) (top : Ordinal V)

noncomputable def converseObject (levels : Fin 4 → V) (argument : V) : V :=
  formulaObject ladder top levels 2 converseFormula ![argument]

noncomputable def universalColumnObject (levels : Fin 5 → V) (argument : V) : V :=
  formulaObject ladder top levels 0 universalColumnFormula ![argument]

theorem converse_mem {levels : Fin 4 → V} (slice : ProperSlice top levels) (argument : V) :
    converseObject ladder top levels argument ∈ value (types ladder top) (levels 3) :=
  formulaObject_mem ladder top levels 2 converseFormula ![argument] (slice.bounded 3) (slice.proper 3)

theorem universalColumn_mem {levels : Fin 5 → V} (slice : ProperSlice top levels) (argument : V) :
    universalColumnObject ladder top levels argument ∈ value (types ladder top) (levels 1) :=
  formulaObject_mem ladder top levels 0 universalColumnFormula ![argument] (slice.bounded 1) (slice.proper 1)

theorem converse_spec {levels : Fin 4 → V} (slice : ProperSlice top levels)
    {argument point : V} (argumentIn : argument ∈ value (types ladder top) (levels 3))
    (pointIn : point ∈ value (types ladder top) (levels 2)) :
    point ∈ objectExtension (pool ladder top) (books ladder top) (decoders ladder top)
      (converseObject ladder top levels argument) (levels 2) ↔
        ∃ first ∈ value (types ladder top) (levels 0), ∃ second ∈ value (types ladder top) (levels 0),
          point = orderedObject ladder top (levels 0) (levels 1) (levels 2) first second ∧
            orderedObject ladder top (levels 0) (levels 1) (levels 2) second first ∈
              objectExtension (pool ladder top) (books ladder top) (decoders ladder top) argument (levels 2) := by
  have spec := formulaObject_spec ladder top levels slice.bounded slice.proper slice.increases
    2 converseFormula ![argument] (by intro i; rw [Fin.fin_one_eq_zero i]; exact argumentIn) point
  simp only [show (2 : Fin 3).castSucc = (2 : Fin 4) from rfl] at spec
  rw [converseObject,spec]
  simp only [pointIn,true_and]
  change (∃ first, first ∈ typeAt (pool ladder top) (types ladder top) (levels 0) ∧
    ∃ second, second ∈ typeAt (pool ladder top) (types ladder top) (levels 0) ∧
    ∃ reverse, reverse ∈ typeAt (pool ladder top) (types ladder top) (levels 2) ∧
      (orderedFormula (height := 4) (sorts := ![2,0,0,2,3]) 2 1 3 1 rfl rfl rfl).Holds
        (pool ladder top) (types ladder top) (books ladder top) (decoders ladder top) levels ![reverse,second,first,point,argument] ∧
      (orderedFormula (height := 4) (sorts := ![2,0,0,2,3]) 1 2 0 1 rfl rfl rfl).Holds
        (pool ladder top) (types ladder top) (books ladder top) (decoders ladder top) levels ![reverse,second,first,point,argument] ∧
      reverse ∈ objectExtension (pool ladder top) (books ladder top) (decoders ladder top) argument (levels 2)) ↔ _
  rw [typeAt_proper (slice.proper 0),typeAt_proper (slice.proper 2)]
  apply exists_congr
  intro first
  apply and_congr_right
  intro firstIn
  apply exists_congr
  intro second
  apply and_congr_right
  intro secondIn
  have readback (reverse : V) (reverseIn : reverse ∈ value (types ladder top) (levels 2)) :=
    and_congr (orderedFormula_slice ladder top (length := 2) (sorts := ![2,0,0,2,3]) 2 1 3 1 rfl rfl rfl slice
      ((((((TypedEnvironment.empty ladder top levels).cons argumentIn).cons pointIn).cons firstIn).cons secondIn).cons reverseIn))
      (and_congr (orderedFormula_slice ladder top (length := 2) (sorts := ![2,0,0,2,3]) 1 2 0 1 rfl rfl rfl slice
        ((((((TypedEnvironment.empty ladder top levels).cons argumentIn).cons pointIn).cons firstIn).cons secondIn).cons reverseIn))
        (Iff.rfl (a := reverse ∈ objectExtension (pool ladder top) (books ladder top) (decoders ladder top) argument (levels 2))))
  constructor
  · rintro ⟨reverse,reverseIn,holds⟩
    obtain ⟨pointEq,reverseEq,member⟩ := (readback reverse reverseIn).mp holds
    exact ⟨pointEq,reverseEq ▸ member⟩
  · rintro ⟨pointEq,member⟩
    have reverseIn := ordered_mem ladder top (lower := levels 0) (middle := levels 1)
      (slice.bounded 2) (slice.proper 2) second first
    exact ⟨_,reverseIn,(readback _ reverseIn).mpr ⟨pointEq,rfl,member⟩⟩

theorem universalColumn_spec {levels : Fin 5 → V} (slice : ProperSlice top levels)
    {argument point : V} (argumentIn : argument ∈ value (types ladder top) (levels 4))
    (pointIn : point ∈ value (types ladder top) (levels 0)) :
    point ∈ objectExtension (pool ladder top) (books ladder top) (decoders ladder top)
      (universalColumnObject ladder top levels argument) (levels 0) ↔
        ∀ object, object ∈ value (types ladder top) (levels 1) →
          orderedObject ladder top (levels 1) (levels 2) (levels 3) object (singletonObject (levels 0) point) ∈
            objectExtension (pool ladder top) (books ladder top) (decoders ladder top) argument (levels 3) := by
  have spec := formulaObject_spec ladder top levels slice.bounded slice.proper slice.increases
    0 universalColumnFormula ![argument] (by intro i; rw [Fin.fin_one_eq_zero i]; exact argumentIn) point
  simp only [show (0 : Fin 4).castSucc = (0 : Fin 5) from rfl] at spec
  rw [universalColumnObject,spec]
  simp only [pointIn,true_and]
  change (∀ object, object ∈ typeAt (pool ladder top) (types ladder top) (levels 1) →
    ∃ single, single ∈ typeAt (pool ladder top) (types ladder top) (levels 1) ∧
    ∃ pair, pair ∈ typeAt (pool ladder top) (types ladder top) (levels 3) ∧
      (singletonFormula (height := 5) (sorts := ![3,1,1,0,4]) 3 1 rfl).Holds
        (pool ladder top) (types ladder top) (books ladder top) (decoders ladder top) levels ![pair,single,object,point,argument] ∧
      (orderedFormula (height := 5) (sorts := ![3,1,1,0,4]) 2 1 0 2 rfl rfl rfl).Holds
        (pool ladder top) (types ladder top) (books ladder top) (decoders ladder top) levels ![pair,single,object,point,argument] ∧
      pair ∈ objectExtension (pool ladder top) (books ladder top) (decoders ladder top) argument (levels 3)) ↔ _
  rw [typeAt_proper (slice.proper 1),typeAt_proper (slice.proper 3)]
  apply forall_congr'
  intro object
  apply imp_congr_right
  intro objectIn
  have readback (single pair : V) (singleIn : single ∈ value (types ladder top) (levels 1))
      (pairIn : pair ∈ value (types ladder top) (levels 3)) :=
    and_congr (singletonFormula_slice ladder top (length := 3) (sorts := ![3,1,1,0,4]) 3 1 rfl slice
      ((((((TypedEnvironment.empty ladder top levels).cons argumentIn).cons pointIn).cons objectIn).cons singleIn).cons pairIn))
      (and_congr (orderedFormula_slice ladder top (length := 3) (sorts := ![3,1,1,0,4]) 2 1 0 2 rfl rfl rfl slice
        ((((((TypedEnvironment.empty ladder top levels).cons argumentIn).cons pointIn).cons objectIn).cons singleIn).cons pairIn))
        (Iff.rfl (a := pair ∈ objectExtension (pool ladder top) (books ladder top) (decoders ladder top) argument (levels 3))))
  constructor
  · rintro ⟨single,singleIn,pair,pairIn,holds⟩
    obtain ⟨singleEq,pairEq,member⟩ := (readback single pair singleIn pairIn).mp holds
    change single = singletonObject (levels 0) point at singleEq
    change pair = orderedObject ladder top (levels 1) (levels 2) (levels 3) object single at pairEq
    simpa only [singleEq,pairEq] using member
  · intro member
    have singleIn := singleton_mem ladder top (slice.bounded 1) (slice.proper 0) (slice.increases 0) pointIn
    have pairIn := ordered_mem ladder top (lower := levels 1) (middle := levels 2)
      (slice.bounded 3) (slice.proper 3) object (singletonObject (levels 0) point)
    exact ⟨_,singleIn,_,pairIn,(readback _ _ singleIn pairIn).mpr ⟨rfl,rfl,member⟩⟩

end OpenTuring.SetTheory.Supported.Tower.TypedRelations
