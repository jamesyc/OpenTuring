module
public import I3_276.Search.SourceHalting
public import I3_276.Search.SchedulerSimulation
public import I3_276.Search.ConcreteLayout
public import I3_276.Proof.Positive

open OpenTuring.Logic.Membership
@[expose] public section

open I3_276.Shared

open OpenTuring
namespace I3_276
open OpenTuring.Calculus.RelationEquations OpenTuring.Machine.Packed OpenTuring.Logic.FirstOrder

/-- Exact equivalence for the attached table on the standard blank tape. -/
theorem shared_nonhalting_iff_consistency : (¬ OpenTuring.PartialRun.Halts (OpenTuring.Machine.Packed.step machine) blank) ↔ Theory.Consistent := by
  have run := Search.scheduler_simulates Search.concrete_layout (⟨0,0,0⟩ : Enumeration.State) 0
  have zero : (Search.withScratch ⟨0,0,0⟩ 0).store = fun _ => 0 :=
    OpenTuring.Equational.SearchProgram.Scheduler.store_initial
  unfold Search.entryState at run
  rw [zero] at run
  exact (not_congr (Search.literal_iff_source.trans run)).trans Enumeration.nontermination_iff_consistency

theorem halting_unprovable (h : Theory.ArithmeticSigma1Sound) : ¬ Theory.Provable haltingSentence :=
  halting_unprovable_of_nonhalting h (shared_nonhalting_iff_consistency.mpr (OpenTuring.Logic.FirstOrder.sigmaReading.consistent_of_soundness OpenTuring.Theory.I3.ZFCI3Axiom h))

end I3_276
