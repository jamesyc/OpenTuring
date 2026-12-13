module
public import I3_276.Search.TrialMark
public import I3_276.Search.RowResult
open OpenTuring (Store)

@[expose] public section

open OpenTuring
namespace I3_276.Search
open OpenTuring.Calculus.RelationEquations OpenTuring.Machine.Packed
open OpenTuring.Equational.SearchProgram (Scheduler TrialHeader TrieInput)
open Enumeration (trial)

def withScratch (s : Enumeration.State) (v : Nat) : Scheduler :=
  ⟨s.index,s.pending,s.incumbent,v⟩

theorem begin_withScratch (s : Enumeration.State) (v : Nat) :
    (withScratch s v).begin = withScratch s.begin v := by
  by_cases z : s.pending = 0 <;> simp [Scheduler.begin,Enumeration.State.begin,OpenTuring.Search.NatSentinelScheduler.State.begin,withScratch,z]

/-- A complete trial, including all context iterations, selector forks, the
residual comparison, and the physical program's halt or return to entry. -/
theorem one_round (s : Enumeration.State) (v : Nat) :
    let T := Enumeration.trial s.begin.pending s.begin.incumbent
    ∃ loaded compared slack,
      Runs (program .entry) (withScratch s v).store (.go .context) loaded ∧
      Visits .context loaded .rows compared ∧
      Runs (program .rows) compared (if T.1 = 1 then .halt else .go .entry)
        (withScratch ⟨s.begin.index,T.2,if T.1 = 1 then 0 else T.1⟩ slack).store := by
  let b := withScratch s.begin v
  let h := TrialHeader.decode s.begin.pending
  let start := TrieInput b h
  let choice := Enumeration.choose h.dictionary h.selectors
  let tokens := TokenTrial.words choice.1.branch h.dictionary
  have header := I3_276.SchedulerProof.literal_header_replay (withScratch s v)
  rw [begin_withScratch] at header
  obtain ⟨loaded,compared,entry,ctx,readDict⟩ := header
  have store0 : start (reg goal) = 0 := by
    simp [start,TrieInput,Scheduler.store,Store.set,withScratch,b,reg,goal,
      OpenTuring.Equational.SearchProgram.np,OpenTuring.Equational.SearchProgram.pl,OpenTuring.Equational.SearchProgram.fr,
      OpenTuring.Equational.SearchProgram.tmp,OpenTuring.Equational.SearchProgram.lv,OpenTuring.Equational.SearchProgram.dc,
      OpenTuring.Equational.SearchProgram.gues]
  have queue : start (reg pl) = h.selectors := by rfl
  have dict : start (reg dc) = h.dictionary := by rfl
  have idx : start (reg np) = s.begin.index := by rfl
  have free : start 11 = 0 := by rfl
  have rows := RowPaths.run_rows start (TrieInput.scratch b h) store0
  simp only [dict,queue] at rows
  obtain ⟨out,rowExec,clean,rest,front,back,mark,_,index,unused⟩ := rows
  have finish : OpenTuring.Equational.SearchProgram.finalMark out = (trial s.begin.pending s.begin.incumbent).1 := by
    change OpenTuring.Equational.SearchProgram.markedIf (out (reg guess)) (out (reg fr) = out (reg lv)) = _
    simp only [front,back,mark]
    exact I3_276.SchedulerProof.actual_trial_mark b h tokens.1 tokens.2
  have outRun := output_replay out clean (unused.trans free)
  rw [index,idx,rest,finish] at outRun
  have gate := I3_276.SchedulerProof.literal_gate s.begin.index choice.2
      (trial s.begin.pending s.begin.incumbent).1 (out (reg tmp))
  refine ⟨loaded,compared,out (reg tmp),entry,ctx,?_⟩
  change Runs (.seq [read dc,trie RowPaths.depth words,outputFragment,gateFragment]) compared _ _
  apply Runs.cons readDict
  apply Runs.cons rowExec
  apply Runs.cons outRun
  apply Runs.consExit _ gate
  split <;> decide
end I3_276.Search
