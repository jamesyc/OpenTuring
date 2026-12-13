module
public import I3_276.Search.Round
open OpenTuring (Store)

open OpenTuring.Machine.Simulation (Terminates)
@[expose] public section

open OpenTuring
namespace I3_276.Search
open OpenTuring.Calculus.RelationEquations OpenTuring.Machine.Packed

inductive StopsIn (c : Code) : Nat → State → Prop
  | stop : sourceStep c s = none → StopsIn c 0 s
  | next : sourceStep c s = some t → StopsIn c n t → StopsIn c (n+1) s

theorem counted {c s} (h : Terminates (sourceStep c) s) : ∃ n, StopsIn c n s := by
  induction h with
  | stop h => exact ⟨0,.stop h⟩
  | advance h _ ih => obtain ⟨n,p⟩ := ih; exact ⟨n+1,.next h p⟩

theorem budget_after {c s t} (p : Path c s t) {n} (h : StopsIn c n s) :
    ∃ k ≤ n, StopsIn c k t := by
  induction p generalizing n with
  | refl => exact ⟨_,Nat.le_refl _,h⟩
  | cons e _ ih =>
    cases h with
    | stop h => rw [e] at h; contradiction
    | next e' h =>
      obtain rfl := Option.some.inj (e.symm.trans e')
      obtain ⟨k,l,t⟩ := ih h
      exact ⟨k,by omega,t⟩

theorem strict_after {c s t} (p : Path c s t) (ne : s ≠ t) {n} (h : StopsIn c n s) :
    ∃ k < n, StopsIn c k t := by
  cases p with
  | refl => contradiction
  | cons e tail =>
    cases h with
    | stop h => rw [e] at h; contradiction
    | next e' h =>
      obtain rfl := Option.some.inj (e.symm.trans e')
      obtain ⟨k,l,t⟩ := budget_after tail h
      exact ⟨k,by omega,t⟩

def entryState (s : Enumeration.State) (v : Nat) :=
  stateOf (labelPC .entry) (withScratch s v).store

theorem round_refines {c : Code} (placed : ∀ l, Layout c (program l) (labelPC l) c.size)
    (s : Enumeration.State) (v : Nat) :
    match Enumeration.next s with
    | none => Terminates (sourceStep c) (entryState s v)
    | some t => ∃ w mid, entryState s v ≠ mid ∧ Path c (entryState s v) mid ∧ Path c mid (entryState t w) := by
  let T := Enumeration.trial s.begin.pending s.begin.incumbent
  obtain ⟨loaded,compared,w,e,ctx,row⟩ := one_round s v
  have entry : Path c (entryState s v) (stateOf (labelPC .context) loaded) := runs_refine e (placed .entry)
  have trace := Visits.refines placed ctx
  change Runs _ _ (if T.1 = 1 then .halt else .go .entry) _ at row
  unfold Enumeration.next OpenTuring.Search.NatSentinelScheduler.next
  by_cases found : T.1 = 1
  · simp only [show (Enumeration.trial s.begin.pending s.begin.incumbent).1 = 1 from found, ↓reduceIte]
    rw [ite_eq_left found] at row
    exact (entry.trans trace).terminates (runs_refine row (placed .rows))
  · simp only [show (Enumeration.trial s.begin.pending s.begin.incumbent).1 ≠ 1 from found,↓reduceIte]
    simp only [T,show (Enumeration.trial s.begin.pending s.begin.incumbent).1 ≠ 1 from found,↓reduceIte] at row
    refine ⟨w,_,?_,entry,trace.trans (runs_refine row (placed .rows))⟩
    intro eq
    have impossible := congrArg OpenTuring.RegisterMachine.State.pc eq
    exact (by decide : labelPC .entry ≠ labelPC .context) impossible

theorem scheduler_simulates {c : Code} (placed : ∀ l, Layout c (program l) (labelPC l) c.size)
    (s : Enumeration.State) (v : Nat) :
    Terminates (sourceStep c) (entryState s v) ↔ Terminates Enumeration.next s := by
  constructor
  · intro halted
    obtain ⟨n,steps⟩ := counted halted
    clear halted
    induction n using Nat.strongRecOn generalizing s v with
    | ind n ih =>
      have round := round_refines placed s v
      cases e : Enumeration.next s with
      | none => exact .stop e
      | some t =>
        rw [e] at round
        obtain ⟨w,mid,ne,p,q⟩ := round
        obtain ⟨k,lt,rest⟩ := strict_after p ne steps
        obtain ⟨j,le,go⟩ := budget_after q rest
        exact .advance e (ih j (by omega) t w go)
  · intro h
    induction h generalizing v with
    | @stop s h => simpa only [h] using round_refines placed s v
    | @advance s t e _ ih =>
      have round := round_refines placed s v
      rw [e] at round
      obtain ⟨w,_,_,p,q⟩ := round
      exact (p.trans q).terminates (ih w)

end I3_276.Search
