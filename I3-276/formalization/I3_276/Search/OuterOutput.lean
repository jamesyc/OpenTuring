module
public import I3_276.Search.OuterInput
public import I3_276.Proof.Enumeration
public import OpenTuring.Calculus.GuardedEquations.Search.TrialFronts
open OpenTuring (Store)

@[expose] public section

open OpenTuring
namespace I3_276.Search

open OpenTuring.Calculus.RelationEquations OpenTuring.Machine.Packed

def gateFragment := Stmt.branch guess
    (.branch guess (.seq [.inc fr,.inc fr,move guess fr,.go .entry]) .halt) (.go .entry)

theorem output_replay (s : (Store Nat (Fin 12))) (ready : OpenTuring.Equational.SearchProgram.Scratch s) (unused : s 11 = 0) :
    Runs outputFragment s .normal (OpenTuring.Equational.SearchProgram.gateStore (s (reg np)) (s (reg pl))
      (OpenTuring.Equational.SearchProgram.finalMark s) (s (reg tmp))) := by
  have h := (OpenTuring.Equational.SearchProgram.run_output s ready ((clearedFrame_iff s).mpr unused)).block
  exact (replayRules.block replayRules.output_list h).2

end I3_276.Search
namespace I3_276.SchedulerProof
open OpenTuring.Equational OpenTuring.Equational.SearchProgram
open OpenTuring.Calculus.RelationEquations OpenTuring.Machine.Packed OpenTuring.Compiler
theorem literal_gate (idx tail marker tmpWord : Nat) :
    I3_276.Search.Runs I3_276.Search.gateFragment (gateStore idx tail marker tmpWord)
      (if marker = 1 then .halt else .go .entry)
      ((Scheduler.mk idx tail (if marker = 1 then 0 else marker) tmpWord).store) := by
  let base := (Scheduler.mk idx tail 0 tmpWord).store
  have zero : base gues = 0 := by simp [base,Scheduler.store,Store.set,np,pl,fr,tmp,gues]
  have base0 : base.set gues 0 = base := by simpa only [zero] using Store.set_same base gues
  cases marker with
  | zero =>
    change I3_276.Search.Runs _ (base.set gues 0) (.go .entry) base
    rw [base0]
    exact .zero zero (.go _ _)
  | succ m =>
    cases m with
    | zero =>
      change I3_276.Search.Runs _ (base.set gues 1) .halt base
      apply I3_276.Search.Runs.pos (by change (base.set gues 1) gues ≠ 0; simp)
      have one : I3_276.Search.debit (base.set gues 1) I3_276.Search.guess = base := by
        change (base.set gues 1).set gues ((base.set gues 1) gues - 1) = _
        rw [Store.get_set,Store.set_set]; exact base0
      rw [one]
      exact .zero zero (.halt _)
    | succ m =>
      let s := base.set gues (m+2)
      let t := base.set gues m
      let a := t.set fr 1
      let b := a.set fr 2
      change I3_276.Search.Runs _ s (.go .entry) (Scheduler.mk idx tail (m+2) tmpWord).store
      have first : I3_276.Search.debit s I3_276.Search.guess = base.set gues (m+1) := by
        change (base.set gues (m+2)).set gues ((base.set gues (m+2)) gues - 1) = _
        rw [Store.get_set,Store.set_set]; rfl
      have second : I3_276.Search.debit (base.set gues (m+1)) I3_276.Search.guess = t := by
        change (base.set gues (m+1)).set gues ((base.set gues (m+1)) gues - 1) = _
        rw [Store.get_set,Store.set_set]; rfl
      have add1 : I3_276.Search.Runs (.inc I3_276.Search.fr) t .normal a := by
        have h : t fr = 0 := by simp [t,base,Scheduler.store,Store.set,np,pl,fr,tmp,gues]
        simpa only [show I3_276.Search.reg I3_276.Search.fr = fr from rfl,h,Nat.zero_add] using
          I3_276.Search.Runs.inc t I3_276.Search.fr
      have add2 : I3_276.Search.Runs (.inc I3_276.Search.fr) a .normal b := by
        have h : a fr = 1 := Store.get_set _ _ _
        simpa only [show I3_276.Search.reg I3_276.Search.fr = fr from rfl,h,Nat.reduceAdd] using
          I3_276.Search.Runs.inc a I3_276.Search.fr
      have moveIt := Source.run_move (a := gues) (b := fr) (by decide) b
      have fin : (b.set gues 0).set fr (b fr + b gues) = (Scheduler.mk idx tail (m+2) tmpWord).store := by
        funext i
        by_cases h : i = 4 <;> by_cases hh : i = 3 <;>
          simp [b,a,t,base,Scheduler.store,Store.set,h,hh,fr,gues,np,pl,tmp] <;> omega
      rw [fin] at moveIt
      apply I3_276.Search.Runs.pos (by change s gues ≠ 0; simp [s])
      rw [first]
      apply I3_276.Search.Runs.pos (by change (base.set gues (m+1)) gues ≠ 0; simp)
      rw [second]
      exact .cons add1 (.cons add2 (.cons (I3_276.Search.replayRules.move _ _ moveIt).2
        (.consExit (by decide) (.go _ _))))

end I3_276.SchedulerProof
