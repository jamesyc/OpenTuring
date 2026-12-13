module
public import OpenTuring.SetTheory.BinaryHistory.Basic

@[expose] public section
namespace OpenTuring.SetTheory.Arithmetic
open OpenTuring.Logic.FirstOrder
open OpenTuring.Machine.Binary (Transition)

variable {V : Type u} (E : V → V → Prop)

theorem move_iff (read write : Bool) (direction : OpenTuring.Machine.Binary.Direction) (next : Nat)
    (s t : Internal.Configuration V) :
    Internal.Move E read write (match direction with | .right => true | .left => false) next s t ↔
      Numeral E next t.state ∧ TapeMove E read write direction s.left s.right t.left t.right := by
  cases direction with
  | right =>
    simp only [Internal.Move, TapeMove, ite_true]
    constructor
    · rintro ⟨tail, readOk, stateOk, rest⟩
      exact ⟨stateOk, tail, readOk, rest⟩
    · rintro ⟨stateOk, tail, readOk, rest⟩
      exact ⟨tail, readOk, stateOk, rest⟩
  | left =>
    simp only [Internal.Move, TapeMove, Bool.false_eq_true, ite_false]
    constructor
    · rintro ⟨tail, readOk, stateOk, left, bit, middle, leftOk, eq, rest⟩
      subst left
      exact ⟨stateOk, tail, readOk, bit, middle, leftOk, rest⟩
    · rintro ⟨stateOk, tail, readOk, bit, middle, leftOk, rest⟩
      exact ⟨tail, readOk, stateOk, t.left, bit, middle, leftOk, rfl, rest⟩

/-- Reuse the same internal time and graphs when the three local predicates
transport. The zero witness is available to the initial-state adapter. -/
theorem HaltingHistory.map
    {step step' : Internal.Configuration V → Internal.Configuration V → Prop}
    {initial initial' : V → Internal.Configuration V → Prop}
    {terminal terminal' : Internal.Configuration V → Prop}
    (edges : ∀ s t, step s t → step' s t)
    (starts : ∀ z c, Empty E z → initial z c → initial' z c)
    (stops : ∀ c, terminal c → terminal' c)
    (history : HaltingHistory E step initial terminal) :
    HaltingHistory E step' initial' terminal' := by
  obtain ⟨k, dom, z, qs, ls, rs, hk, hd, hz, hq, hl, hr, first, steps, last⟩ := history
  obtain ⟨q, l, r, aq, al, ar, beginRun⟩ := first
  obtain ⟨q', l', r', aq', al', ar', endRun⟩ := last
  refine ⟨k, dom, z, qs, ls, rs, hk, hd, hz, hq, hl, hr,
    ⟨q, l, r, aq, al, ar, starts _ _ hz beginRun⟩, ?_,
    ⟨q', l', r', aq', al', ar', stops _ endRun⟩⟩
  intro i hi
  obtain ⟨j,hj,u,v,w,x,y,z',hu,hv,hw,hx,hy,hz',move⟩ := steps i hi
  exact ⟨j,hj,u,v,w,x,y,z',hu,hv,hw,hx,hy,hz',edges _ _ move⟩

theorem haltingHistory_congr
    {step : Internal.Configuration V → Internal.Configuration V → Prop}
    {initial initial' : V → Internal.Configuration V → Prop}
    {terminal terminal' : Internal.Configuration V → Prop}
    (starts : ∀ z c, Empty E z → (initial z c ↔ initial' z c))
    (stops : ∀ c, terminal c ↔ terminal' c) :
    HaltingHistory E step initial terminal ↔ HaltingHistory E step initial' terminal' :=
  ⟨HaltingHistory.map E (fun _ _ => id) (fun z c hz => (starts z c hz).mp) (fun c => (stops c).mp),
   HaltingHistory.map E (fun _ _ => id) (fun z c hz => (starts z c hz).mpr) (fun c => (stops c).mpr)⟩

/-- State relabeling which leaves numeric codes and every original row intact.
No condition on the new rows is needed for forward transport. -/
theorem history_of_table_map {Q : Type v} {R : Type w}
    {code : Q → Nat} {code' : R → Nat} {table : Transition Q} {table' : Transition R}
    {initial : V → Internal.Configuration V → Prop}
    (f : Q → R) (codes : ∀ q, code' (f q) = code q)
    (rows : ∀ q b, table' (f q) b =
      (table q b).map (fun a => ⟨a.write,a.direction,f a.next⟩)) :
    HaltingHistory E (BinaryStep E code table) initial (MissingBinaryRow E code table) →
    HaltingHistory E (BinaryStep E code' table') initial (MissingBinaryRow E code' table') := by
  refine HaltingHistory.map E ?_ (fun _ _ _ => id) ?_
  · rintro s t ⟨q,b,a,row,state,move⟩
    refine ⟨f q,b,⟨a.write,a.direction,f a.next⟩,?_,?_,?_⟩
    · rw [rows, row]; rfl
    · rw [codes]; exact state
    · simpa only [codes] using move
  · rintro c ⟨q,b,tail,row,state,read⟩
    refine ⟨f q,b,tail,?_,?_,read⟩
    · rw [rows, row]; rfl
    · rw [codes]; exact state

end OpenTuring.SetTheory.Arithmetic
