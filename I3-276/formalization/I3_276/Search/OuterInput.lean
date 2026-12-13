module
public import I3_276.Search.Outer
public import OpenTuring.Calculus.GuardedEquations.Search.TrialInput
open OpenTuring (Store)

@[expose] public section

open OpenTuring
namespace I3_276.SchedulerProof
open OpenTuring.Equational OpenTuring.Equational.SearchProgram
open OpenTuring.Calculus.RelationEquations OpenTuring.Machine.Packed OpenTuring.Compiler
open OpenTuring.Compiler.Source (LineRuns prefixSummary ifZeroElseDecrement)
theorem literal_header_replay (original : Scheduler) :
    ∃ loaded compared, I3_276.Search.Runs (I3_276.Search.program .entry) original.store (.go .context) loaded ∧
      I3_276.Search.Visits .context loaded .rows compared ∧
      I3_276.Search.Runs (I3_276.Search.read I3_276.Search.dc) compared .normal
        (TrieInput original.begin (TrialHeader.decode original.begin.pending)) := by
  let s := original.begin
  let h := TrialHeader.decode s.pending
  let unpaired := produceEffect s.store
  let loaded := (unpaired.set pl (OpenTuring.Encoding.Pairing.Cantor.unpair (unpaired pl)).2).set goal
    (unpaired goal + (OpenTuring.Encoding.Pairing.Cantor.unpair (unpaired pl)).1)
  let compared := contextResult h.position h.reverse loaded
  have proposal : Executes produce s.store .normal unpaired :=
    run_produce s.store s.scratch
      (by simp [Scheduler.store,Store.set,np,pl,fr,tmp,gues])
      (by simp [Scheduler.store,Store.set,np,pl,fr,tmp,lv])
  have clean₁ : Scratch unpaired := by
    refine ⟨?_,?_,?_⟩ <;>
      simp [unpaired,produceEffect,Scheduler.store,Store.set,goal,np,pl,fr,tmp,gues,lv,expected,tok,u]
  have setup : Executes (read goal) unpaired .normal loaded :=
    run_read (by decide) (by decide) unpaired clean₁.tokenEmpty clean₁.auxiliaryEmpty
  have clean₂ : Scratch loaded := by
    refine ⟨?_,?_,?_⟩ <;>
      simp [loaded,unpaired,produceEffect,Scheduler.store,Store.set,goal,np,pl,fr,tmp,gues,lv,expected,tok,u]
  have code : loaded goal = 2*h.position+h.reverse.toNat := by
    rw [← h.context_value]
    simp [loaded,unpaired,produceEffect,h,TrialHeader.decode,Scheduler.store,Store.set,goal,np,pl,fr,tmp,gues,lv]
  have context := I3_276.Search.context_to_rows _ _ loaded clean₂ code
  have clean₃ : Scratch compared := by
    refine ⟨?_,?_,?_⟩ <;>
      simp [compared,contextResult,loaded,unpaired,produceEffect,Scheduler.store,Store.set,
        goal,np,pl,fr,tmp,gues,lv,expected,tok,u]
  have readDict := run_read (target := dc) (by decide) (by decide) compared
    clean₃.tokenEmpty clean₃.auxiliaryEmpty
  have output : ((compared.set pl (OpenTuring.Encoding.Pairing.Cantor.unpair (compared pl)).2).set dc
        (compared dc + (OpenTuring.Encoding.Pairing.Cantor.unpair (compared pl)).1)) = TrieInput s h := by
    funext r
    by_cases q : r = 1 <;> by_cases l : r = 3 <;> by_cases b : r = 5 <;>
      by_cases g : r = 4 <;> by_cases d : r = 6 <;> by_cases a : r = 2 <;>
      simp [TrieInput,compared,contextResult,loaded,unpaired,produceEffect,
        TrialHeader.prefix,h,TrialHeader.decode,Scheduler.store,Store.set,
        q,l,b,g,d,a,goal,np,pl,fr,tmp,gues,lv,dc]
  rw [output] at readDict
  have first : I3_276.Search.Runs (I3_276.Search.program .entry) original.store (.go .context) loaded :=
    .cons ((I3_276.Search.ifZeroElseDecrement_replay I3_276.Search.replayRules.restart) (run_begin original)).2
      (.cons (I3_276.Search.replayRules.produce proposal).2 (.cons ((I3_276.Search.replayRules.read I3_276.Search.goal) setup).2 (.consExit (by decide) (.go _ _))))
  exact ⟨loaded,compared,first,context,(I3_276.Search.replayRules.read I3_276.Search.dc readDict).2⟩

end I3_276.SchedulerProof
