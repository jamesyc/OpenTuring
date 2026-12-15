module
public import OpenTuring.SetTheory.Supported.TypedRelationsBasic

/-! Fixed sorted formulas for singleton, unordered-pair, and ordered-pair
relations. The readback lemmas identify their witnesses with the concrete
operations of the actual supported tower. -/
@[expose] public section
namespace OpenTuring.SetTheory.Supported.Tower.TypedRelations
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.Logic.Membership
open OpenTuring.SetTheory.Order
open TypedOperations

def equivalent {height n : Nat} {sorts : Fin n → Fin height}
    (first second : TypedFormula sorts) : TypedFormula sorts :=
  .both (.implies first second) (.implies second first)

def unorderedFormula {height n : Nat} {sorts : Fin n → Fin height}
    (first second result : Fin n) (same : sorts first = sorts second)
    (next : NextSort (sorts first) (sorts result)) : TypedFormula sorts :=
  .all (sorts first)
    (equivalent (.member 0 result.succ next)
      (.either (.equal 0 first.succ rfl) (.equal 0 second.succ same)))

def singletonFormula {height n : Nat} {sorts : Fin n → Fin height}
    (point result : Fin n) (next : NextSort (sorts point) (sorts result)) : TypedFormula sorts :=
  unorderedFormula point point result rfl next

def orderedFormula {height n : Nat} {sorts : Fin n → Fin height}
    (first second result : Fin n) (middle : Fin height)
    (same : sorts first = sorts second)
    (firstNext : NextSort (sorts first) middle)
    (secondNext : NextSort middle (sorts result)) : TypedFormula sorts :=
  .ex middle (.ex middle
    (.both (unorderedFormula first.succ.succ first.succ.succ 1 rfl firstNext)
      (.both (unorderedFormula first.succ.succ second.succ.succ 0 same firstNext)
        (unorderedFormula 1 0 result.succ.succ rfl secondNext))))

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem unorderedFormula_holds {height n : Nat} {sorts : Fin n → Fin height}
    (first second result : Fin n) (same : sorts first = sorts second)
    (next : NextSort (sorts first) (sorts result))
    (pool types books decoders : V) (levels : Fin height → V) (env : Fin n → V) :
    (unorderedFormula first second result same next).Holds pool types books decoders levels env ↔
      ∀ point, point ∈ typeAt pool types (levels (sorts first)) →
        (point ∈ objectExtension pool books decoders (env result) (levels (sorts first)) ↔
          point = env first ∨ point = env second) := by
  change (∀ point, point ∈ typeAt pool types (levels (sorts first)) →
    ((point ∈ objectExtension pool books decoders (env result) (levels (sorts first)) →
       point = env first ∨ point = env second) ∧
     (point = env first ∨ point = env second →
       point ∈ objectExtension pool books decoders (env result) (levels (sorts first))))) ↔ _
  exact forall_congr' fun _ => imp_congr_right fun _ => iff_def.symm

theorem singletonFormula_holds {height n : Nat} {sorts : Fin n → Fin height}
    (point result : Fin n) (next : NextSort (sorts point) (sorts result))
    (pool types books decoders : V) (levels : Fin height → V) (env : Fin n → V) :
    (singletonFormula point result next).Holds pool types books decoders levels env ↔
      ∀ x, x ∈ typeAt pool types (levels (sorts point)) →
        (x ∈ objectExtension pool books decoders (env result) (levels (sorts point)) ↔ x = env point) := by
  simpa only [singletonFormula,or_self] using
    unorderedFormula_holds point point result rfl next pool types books decoders levels env

variable {order : DefinableGlobalWellOrder V} (ladder : ClosedLadder order) (top : Ordinal V)

private theorem upper_proper {lower upper : V} (below : lower ∈ upper) : upper ≠ 0 :=
  fun empty => not_mem_empty (by simpa only [empty,zero_def] using below)

theorem unordered_characterization {lower upper first second result : V}
    (upperIn : upper ∈ succ (top : V)) (lowerProper : lower ≠ 0) (below : lower ∈ upper)
    (firstIn : first ∈ value (types ladder top) lower)
    (secondIn : second ∈ value (types ladder top) lower)
    (resultIn : result ∈ value (types ladder top) upper) :
    (∀ point, point ∈ value (types ladder top) lower →
      (point ∈ objectExtension (pool ladder top) (books ladder top) (decoders ladder top) result lower ↔
        point = first ∨ point = second)) ↔ result = unorderedObject ladder top lower upper first second := by
  constructor
  · intro contents
    apply extensionality_on ladder top upperIn (upper_proper below) below lowerProper resultIn
      (unordered_mem ladder top upperIn (upper_proper below) first second)
    intro point inside
    rw [unordered_extension ladder top upperIn lowerProper below firstIn secondIn,mem_insert,mem_singleton_iff]
    exact contents point inside
  · rintro rfl point _
    rw [unordered_extension ladder top upperIn lowerProper below firstIn secondIn,mem_insert,mem_singleton_iff]

theorem singleton_characterization {lower upper point result : V}
    (upperIn : upper ∈ succ (top : V)) (lowerProper : lower ≠ 0) (below : lower ∈ upper)
    (pointIn : point ∈ value (types ladder top) lower)
    (resultIn : result ∈ value (types ladder top) upper) :
    (∀ x, x ∈ value (types ladder top) lower →
      (x ∈ objectExtension (pool ladder top) (books ladder top) (decoders ladder top) result lower ↔ x = point)) ↔
        result = singletonObject lower point := by
  simpa only [or_self,unordered_self ladder top upperIn lowerProper below pointIn] using
    unordered_characterization ladder top upperIn lowerProper below pointIn pointIn resultIn

theorem unorderedFormula_iff {height n : Nat} {sorts : Fin n → Fin height}
    (first second result : Fin n) (same : sorts first = sorts second)
    (next : NextSort (sorts first) (sorts result))
    (levels : Fin height → V) (env : Fin n → V)
    (upperIn : levels (sorts result) ∈ succ (top : V))
    (lowerProper : levels (sorts first) ≠ 0) (below : levels (sorts first) ∈ levels (sorts result))
    (firstIn : env first ∈ value (types ladder top) (levels (sorts first)))
    (secondIn : env second ∈ value (types ladder top) (levels (sorts first)))
    (resultIn : env result ∈ value (types ladder top) (levels (sorts result))) :
    (unorderedFormula first second result same next).Holds
      (pool ladder top) (types ladder top) (books ladder top) (decoders ladder top) levels env ↔
        env result = unorderedObject ladder top (levels (sorts first)) (levels (sorts result)) (env first) (env second) := by
  rw [unorderedFormula_holds,typeAt_proper lowerProper]
  exact unordered_characterization ladder top upperIn lowerProper below firstIn secondIn resultIn

theorem singletonFormula_iff {height n : Nat} {sorts : Fin n → Fin height}
    (point result : Fin n) (next : NextSort (sorts point) (sorts result))
    (levels : Fin height → V) (env : Fin n → V)
    (upperIn : levels (sorts result) ∈ succ (top : V))
    (lowerProper : levels (sorts point) ≠ 0) (below : levels (sorts point) ∈ levels (sorts result))
    (pointIn : env point ∈ value (types ladder top) (levels (sorts point)))
    (resultIn : env result ∈ value (types ladder top) (levels (sorts result))) :
    (singletonFormula point result next).Holds
      (pool ladder top) (types ladder top) (books ladder top) (decoders ladder top) levels env ↔
        env result = singletonObject (levels (sorts point)) (env point) := by
  rw [singletonFormula_holds,typeAt_proper lowerProper]
  exact singleton_characterization ladder top upperIn lowerProper below pointIn resultIn

theorem orderedFormula_iff {height n : Nat} {sorts : Fin n → Fin height}
    (first second result : Fin n) (middle : Fin height)
    (same : sorts first = sorts second)
    (firstNext : NextSort (sorts first) middle) (secondNext : NextSort middle (sorts result))
    (levels : Fin height → V) (env : Fin n → V)
    (upperIn : levels (sorts result) ∈ succ (top : V))
    (lowerProper : levels (sorts first) ≠ 0)
    (firstBelow : levels (sorts first) ∈ levels middle)
    (secondBelow : levels middle ∈ levels (sorts result))
    (firstIn : env first ∈ value (types ladder top) (levels (sorts first)))
    (secondIn : env second ∈ value (types ladder top) (levels (sorts first)))
    (resultIn : env result ∈ value (types ladder top) (levels (sorts result))) :
    (orderedFormula first second result middle same firstNext secondNext).Holds
      (pool ladder top) (types ladder top) (books ladder top) (decoders ladder top) levels env ↔
        env result = orderedObject ladder top (levels (sorts first)) (levels middle)
          (levels (sorts result)) (env first) (env second) := by
  have middleIn := top.succ.ordinal.toIsTransitive.transitive _ upperIn _ secondBelow
  have middleProper := upper_proper firstBelow
  let extended : Fin (n + 2) → Fin height := Fin.cases middle (Fin.cases middle sorts)
  have readback (single pair : V)
      (singleIn : single ∈ value (types ladder top) (levels middle))
      (pairIn : pair ∈ value (types ladder top) (levels middle)) :
      ((unorderedFormula (sorts := extended) first.succ.succ first.succ.succ 1 rfl firstNext).Holds
        (pool ladder top) (types ladder top) (books ladder top) (decoders ladder top) levels (pair :> single :> env) ∧
       (unorderedFormula (sorts := extended) first.succ.succ second.succ.succ 0 same firstNext).Holds
        (pool ladder top) (types ladder top) (books ladder top) (decoders ladder top) levels (pair :> single :> env) ∧
       (unorderedFormula (sorts := extended) 1 0 result.succ.succ rfl secondNext).Holds
        (pool ladder top) (types ladder top) (books ladder top) (decoders ladder top) levels (pair :> single :> env)) ↔
      (single = singletonObject (levels (sorts first)) (env first) ∧
       pair = unorderedObject ladder top (levels (sorts first)) (levels middle) (env first) (env second) ∧
       env result = unorderedObject ladder top (levels middle) (levels (sorts result)) single pair) := by
    rw [unorderedFormula_iff ladder top (sorts := extended) first.succ.succ first.succ.succ 1 rfl firstNext levels (pair :> single :> env)
      middleIn lowerProper firstBelow firstIn firstIn singleIn,
      unorderedFormula_iff ladder top (sorts := extended) first.succ.succ second.succ.succ 0 same firstNext levels (pair :> single :> env)
      middleIn lowerProper firstBelow firstIn secondIn pairIn,
      unorderedFormula_iff ladder top (sorts := extended) 1 0 result.succ.succ rfl secondNext levels (pair :> single :> env)
      upperIn middleProper secondBelow singleIn pairIn resultIn]
    simp only [show extended 1 = middle from rfl,extended,Fin.cases_succ,Fin.cases_zero,
      Matrix.cons_val_succ,Matrix.cons_val_one,Matrix.cons_val_zero]
    rw [unordered_self ladder top middleIn lowerProper firstBelow firstIn]
  change (∃ single, single ∈ typeAt (pool ladder top) (types ladder top) (levels middle) ∧
    ∃ pair, pair ∈ typeAt (pool ladder top) (types ladder top) (levels middle) ∧ _) ↔ _
  simp only [typeAt_proper middleProper]
  constructor
  · rintro ⟨single,singleIn,pair,pairIn,holds⟩
    obtain ⟨rfl,rfl,contents⟩ := (readback single pair singleIn pairIn).mp holds
    exact contents
  · intro contents
    have singleIn := singleton_mem ladder top middleIn lowerProper firstBelow firstIn
    have pairIn := unordered_mem ladder top (lower := levels (sorts first)) middleIn middleProper (env first) (env second)
    refine ⟨_,singleIn,_,pairIn,(readback _ _ singleIn pairIn).mpr ?_⟩
    exact ⟨rfl,rfl,contents⟩

end OpenTuring.SetTheory.Supported.Tower.TypedRelations
