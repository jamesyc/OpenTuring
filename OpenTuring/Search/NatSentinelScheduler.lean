module

public import OpenTuring.Machine.Simulation
public import Mathlib.Logic.Relation

/-! The numeric zero-sentinel scheduler protocol. This specialization preserves
the historical trial timing used by literal implementations. For arbitrary
candidate types, rejection independent of the data domain, and initial-goal
detection, use `OpenTuring.Search.Scheduler`. -/

@[expose] public section

namespace OpenTuring.Search.NatSentinelScheduler

structure State where
  index : Nat
  pending : Nat
  incumbent : Nat

def State.begin (s : State) (initial : Nat) : State :=
  if s.pending = 0 then ⟨s.index+1,s.index,initial⟩ else ⟨s.index,s.pending-1,s.incumbent⟩

def next (initial target : Nat) (trial : Nat → Nat → Nat × Nat) (s : State) : Option State :=
  let b := s.begin initial
  let result := trial b.pending b.incumbent
  if result.1 = target then none else some ⟨b.index,result.2,result.1⟩

open OpenTuring.Machine.Simulation (Terminates)
open Relation (ReflTransGen)

variable {initial target : Nat} {step : Nat → Nat → Prop}
variable {trial : Nat → Nat → Nat × Nat}

/-- Zero marks a rejected candidate. A nonzero incumbent is reached from the
initial word by valid trial edges. -/
def Valid (step : Nat → Nat → Prop) (initial : Nat) (s : State) : Prop :=
  s.incumbent = 0 ∨ ReflTransGen step initial s.incumbent

private theorem valid_begin {s : State} (h : Valid step initial s) : Valid step initial (s.begin initial) := by
  unfold State.begin
  split
  · exact Or.inr .refl
  · exact h

private theorem valid_marker
    (sound : ∀ old input, (trial input old).1 = 0 ∨ step old (trial input old).1)
    (reject : ∀ proposal, ¬step 0 proposal) {s : State} (h : Valid step initial s) : Valid step initial
    ⟨(s.begin initial).index, (trial (s.begin initial).pending (s.begin initial).incumbent).2,
      (trial (s.begin initial).pending (s.begin initial).incumbent).1⟩ := by
  rcases sound (s.begin initial).incumbent (s.begin initial).pending with zero | edge
  · exact Or.inl zero
  · rcases valid_begin h with zero | chain
    · rw [zero] at edge
      exact False.elim (reject _ edge)
    · exact Or.inr (chain.tail edge)

theorem termination_sound (targetNonzero : target ≠ 0)
    (sound : ∀ old input, (trial input old).1 = 0 ∨ step old (trial input old).1)
    (reject : ∀ proposal, ¬step 0 proposal) {s : State} (valid : Valid step initial s) (halt : Terminates (next initial target trial) s) :
    ReflTransGen step initial target := by
  induction halt with
  | @stop s stop =>
    have current := valid_marker sound reject valid
    dsimp only [next] at stop
    split at stop
    next found =>
      rcases current with zero | chain
      · exact False.elim (targetNonzero (found.symm.trans zero))
      · rwa [found] at chain
    next => contradiction
  | @advance s t step _ ih =>
    apply ih
    dsimp only [next] at step
    split at step
    next => contradiction
    next =>
      cases step
      exact valid_marker sound reject valid

/-- The outer queue reaches any prescribed fresh proof number unless it has
already halted. Each trial returns a bounded suffix. -/
private theorem seek (bounded : ∀ old input, (trial input old).2 ≤ input)
    (indexTarget : Nat) (s : State) (bound : s.index ≤ indexTarget)
    (finish : ∀ a : State, a.index = indexTarget → a.pending = 0 → Terminates (next initial target trial) a) :
    Terminates (next initial target trial) s := by
  induction size : (indexTarget-s.index)*(indexTarget+1)+s.pending using Nat.strongRecOn generalizing s with
  | ind measure ih =>
    by_cases arrived : s.index = indexTarget ∧ s.pending = 0
    · exact finish s arrived.1 arrived.2
    · let mark := trial (s.begin initial).pending (s.begin initial).incumbent
      by_cases hit : mark.1 = target
      · exact .stop (by change (if mark.1 = target then none else some _) = none; rw [ite_eq_left hit])
      · let after : State := ⟨(s.begin initial).index,mark.2,mark.1⟩
        have advance : next initial target trial s = some after := by
          change (if mark.1 = target then none else some after) = some after
          rw [ite_eq_right hit]
        have limit : mark.2 ≤ (s.begin initial).pending := bounded ..
        have less : after.index ≤ indexTarget ∧ (indexTarget-after.index)*(indexTarget+1)+after.pending < measure := by
          by_cases empty : s.pending = 0
          · have before : s.index < indexTarget := by omega
            have sub : indexTarget-s.index = indexTarget-(s.index+1)+1 := by omega
            have permitted : mark.2 ≤ s.index := by simpa [State.begin,empty] using limit
            have eq : measure = (indexTarget-(s.index+1))*(indexTarget+1)+(indexTarget+1) := by
              rw [←size,sub,Nat.add_mul,Nat.one_mul,empty,Nat.add_zero]
            simp only [after,State.begin,empty,↓reduceIte,eq]
            exact ⟨by omega,by omega⟩
          · have permitted : mark.2 ≤ s.pending-1 := by simpa [State.begin,empty] using limit
            simp only [after,State.begin,empty,↓reduceIte]
            exact ⟨bound,by omega⟩
        exact .advance advance (ih _ less.2 after less.1 rfl)

private theorem encode_chain
    (complete : ∀ {old proposal}, step old proposal → ∀ tail,
      ∃ input, trial input old = (proposal, tail)) {old : Nat} (chain : ReflTransGen step old target) :
    old = target ∨ ∃ input, ∀ s : State, (s.begin initial).incumbent = old → (s.begin initial).pending = input →
      Terminates (next initial target trial) s := by
  refine ReflTransGen.head_induction_on chain (Or.inl rfl) ?_
  intro old proposal edge _ ih
  rcases ih with rfl | ⟨following,rest⟩
  · obtain ⟨code,run⟩ := complete edge 0
    refine Or.inr ⟨code,fun s current input => .stop ?_⟩
    simp [next,current,input,run]
  · by_cases ends : proposal = target
    · obtain ⟨code,run⟩ := complete edge 0
      refine Or.inr ⟨code,fun s current input => .stop ?_⟩
      simp [next,current,input,run,ends]
    · obtain ⟨code,run⟩ := complete edge (following+1)
      refine Or.inr ⟨code,fun s current input => ?_⟩
      let after : State := ⟨(s.begin initial).index,following+1,proposal⟩
      exact .advance (t := after) (by simp [next,current,input,run,ends,after])
        (rest after (by simp [State.begin,after]) (by simp [State.begin,after]))

theorem termination_complete (different : initial ≠ target)
    (bounded : ∀ old input, (trial input old).2 ≤ input)
    (complete : ∀ {old proposal}, step old proposal → ∀ tail,
      ∃ input, trial input old = (proposal, tail))
    (chain : ReflTransGen step initial target) :
    Terminates (next initial target trial) ⟨0,0,0⟩ := by
  obtain ⟨input,run⟩ := (encode_chain (step := step) complete chain).resolve_left different
  apply seek bounded input _ (Nat.zero_le input)
  intro s index empty
  apply run s
  · simp [State.begin,empty]
  · simp [State.begin,empty,index]

/-- The search halts precisely when a finite chain of valid trials reaches the
target. The trial decoder must reject with zero, return bounded suffixes, and
encode each valid edge with an arbitrary continuation. -/
theorem terminates_iff (targetNonzero : target ≠ 0) (different : initial ≠ target)
    (bounded : ∀ old input, (trial input old).2 ≤ input)
    (sound : ∀ old input, (trial input old).1 = 0 ∨ step old (trial input old).1)
    (reject : ∀ proposal, ¬step 0 proposal)
    (complete : ∀ {old proposal}, step old proposal → ∀ tail,
      ∃ input, trial input old = (proposal, tail)) :
    Terminates (next initial target trial) ⟨0, 0, 0⟩ ↔ ReflTransGen step initial target :=
  ⟨termination_sound targetNonzero sound reject (Or.inl rfl),
    termination_complete (step := step) different bounded complete⟩

end OpenTuring.Search.NatSentinelScheduler
