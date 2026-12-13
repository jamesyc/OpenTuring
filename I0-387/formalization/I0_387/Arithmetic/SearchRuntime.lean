module
public import I0_387.Arithmetic.ProofCompiler
public import I0_387.Arithmetic.ProofStoreInvariant
public import OpenTuring.Search.ReachableCandidates

@[expose] public section

/-! A reusable arithmetic-model scheduler. Its interface describes actual
command boundaries and their literal executions. No external standardness
assumption is imposed on candidates, packet queues, or proof books. -/
namespace I0_387Native.Search
open OpenTuring.Search.ModelScheduler (pendingInput nextIndex)
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open OpenTuring.Internal
open OpenTuring.Calculus.ProofCommands
open ProofCommands
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]


structure Runtime (C : CalculusConfig) (halting : Prop) where
  At : V → V → ProofStore V → Prop
  at_defined : 𝚺ᴬ₁-Relation₃[V] (fun next queue code => At next queue (storeDecode code))
  first : V
  initial : ProofStore V
  initial_at : At first 0 initial
  initial_valid : Carried C initial
  run_packet : ∀ {next queue : V} {s : ProofStore V}, At next queue s →
    ∀ (cmd : Command V) (tail : V), packModelCommand cmd tail = pendingInput next queue →
      match execute C cmd s with
      | none => halting
      | some t => At (nextIndex next queue) tail t
  bound : halting → ∃ b : V, ∀ next queue s, At next queue s → next ≤ b

variable {C : CalculusConfig} {H : Prop} (R : Runtime (V := V) C H)

def outcome (next queue : V) : Option (ProofStore V) → Prop
  | none => H
  | some s => R.At next queue s

theorem run {next queue tail : V} {s : ProofStore V} (here : R.At next queue s)
    (cmd : Command V) (packed : packModelCommand cmd tail = pendingInput next queue) :
    outcome R (nextIndex next queue) tail (execute C cmd s) := R.run_packet here cmd tail packed

private theorem tail_le (cmd : Command V) (tail : V) : tail ≤ packModelCommand cmd tail := by
  have nested (a b : V) : b ≤ cantor a b := by
    simpa only [cantorRight_pair] using cantorRight_le (cantor a b)
  cases cmd with
  | mp p | drop p | nip p | extra p => exact (nested p tail).trans (nested _ _)
  | ax mode p y f => exact (nested f tail).trans ((nested y _).trans ((nested p _).trans (nested _ _)))

def Progress (I : ProofStore V → Prop) : Prop :=
  ∀ {next queue : V} {s : ProofStore V}, R.At next queue s → I s →
    ∃ tail s', tail ≤ pendingInput next queue ∧ R.At (nextIndex next queue) tail s' ∧ I s'

theorem advances (never : ¬H) : Progress R (fun _ => True) := by
  intro next queue s here _
  obtain ⟨cmd, tail, packed⟩ := packModelCommand_surjective (pendingInput next queue)
  have ran := run R here cmd packed
  cases step : execute C cmd s with
  | none => exact (never (by simpa only [step,outcome] using ran)).elim
  | some t => exact ⟨tail,t,packed ▸ tail_le cmd tail,by simpa only [step,outcome] using ran,trivial⟩

theorem preserves {I : ProofStore V → Prop}
    (exec : ∀ cmd s, I s → ∃ t, execute C cmd s = some t ∧ I t) : Progress R I := by
  intro next queue s here known
  obtain ⟨cmd, tail, packed⟩ := packModelCommand_surjective (pendingInput next queue)
  obtain ⟨t, step, valid⟩ := exec cmd s known
  have ran := run R here cmd packed
  exact ⟨tail,t,packed ▸ tail_le cmd tail,by simpa only [step,outcome] using ran,valid⟩

private theorem advances_code {I : ProofStore V → Prop} (progress : Progress R I) :
    OpenTuring.Search.ModelScheduler.Advances
      (fun n q code => R.At n q (storeDecode code)) (fun code => I (storeDecode code)) :=
  OpenTuring.Search.ModelScheduler.advances_of_decode storeCode storeDecode storeDecode_code progress

theorem visits {I : ProofStore V → Prop} {candidate : V} (later : R.first ≤ candidate)
    (progress : Progress R I)
    (defined : 𝚺ᴬ₁-Predicate[V] (fun code => I (storeDecode code)))
    (valid : I R.initial) : ∃ s, R.At candidate 0 s ∧ I s := by
  have here : R.At R.first 0 (storeDecode (storeCode R.initial)) := by
    simpa only [storeDecode_code] using R.initial_at
  obtain ⟨state, arrived, carried⟩ := OpenTuring.Search.ModelScheduler.reaches_candidate
    R.at_defined defined (advances_code R progress) here
    (by simpa only [storeDecode_code] using valid) later
  exact ⟨storeDecode state, arrived, carried⟩

include R in
theorem not_halting_of_consistent (consistent : ¬C.Prov (1 : V)) : ¬H := by
  have progress : Progress R (Carried C) := preserves R (fun cmd _ known => safe_command consistent cmd known)
  have here : R.At R.first 0 (storeDecode (storeCode R.initial)) := by
    simpa only [storeDecode_code] using R.initial_at
  exact OpenTuring.Search.ModelScheduler.not_halting_of_advances R.at_defined
    (carried_decode_definable (C := C)) (advances_code R progress) here
    (by simpa only [storeDecode_code] using R.initial_valid)
    (fun halted => by
      obtain ⟨bound, exactBound⟩ := R.bound halted
      exact ⟨bound, fun n q code reached => exactBound n q (storeDecode code) reached⟩)

end I0_387Native.Search
