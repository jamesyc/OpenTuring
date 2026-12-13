module
public import OpenTuring.Calculus.GuardedEquations.Search.SchedulerInput
@[expose] public section

namespace OpenTuring.Equational.SearchProgram

variable {Reg : Type} [DecidableEq Reg] [RegisterLayout Reg]

open OpenTuring.Calculus.RelationEquations OpenTuring.Compiler
open OpenTuring.Compiler.Source (LineRuns prefixSummary ifZeroElseDecrement)

structure TrialHeader where
  proposal : Nat
  context : Nat
  dictionary : Nat
  selectors : Nat

def TrialHeader.decode (input : Nat) : TrialHeader :=
  let (proposal, afterProposal) := OpenTuring.Encoding.Pairing.Cantor.unpair input
  let (context, afterContext) := OpenTuring.Encoding.Pairing.Cantor.unpair afterProposal
  let (dictionary, selectors) := OpenTuring.Encoding.Pairing.Cantor.unpair afterContext
  ⟨proposal,context,dictionary,selectors⟩

def TrialHeader.encode (h : TrialHeader) : Nat :=
  OpenTuring.Encoding.Pairing.Cantor.pair h.proposal (OpenTuring.Encoding.Pairing.Cantor.pair h.context (OpenTuring.Encoding.Pairing.Cantor.pair h.dictionary h.selectors))

theorem TrialHeader.decode_encode (h : TrialHeader) : decode h.encode = h := by
  cases h
  simp [decode,encode,OpenTuring.Encoding.Pairing.Cantor.unpair_pair]

def TrialHeader.reverse (h : TrialHeader) : Bool := h.context % 2 == 1

def TrialHeader.position (h : TrialHeader) : Nat := h.context / 2

def TrialHeader.prefix (h : TrialHeader) (current : Nat) : Bool × (Nat × Nat) :=
  prefixSummary h.position current h.proposal

theorem TrialHeader.context_value (h : TrialHeader) :
    h.context = 2*h.position + h.reverse.toNat := by
  have cases : h.context % 2 = 0 ∨ h.context % 2 = 1 := Nat.mod_two_eq_zero_or_one _
  rcases cases with w | w <;>
    simp [TrialHeader.position,TrialHeader.reverse,w] <;> omega

theorem TrialHeader.selectors_le (h : Nat) : (decode h).selectors ≤ h := by
  let step := fun n : Nat => (OpenTuring.Encoding.Pairing.Cantor.unpair n).2
  have smaller (n : Nat) : step n ≤ n := by
    simpa only [step,OpenTuring.Encoding.Pairing.Cantor.pair_unpair] using
      OpenTuring.Encoding.Pairing.Cantor.right_le (OpenTuring.Encoding.Pairing.Cantor.unpair n).1 (OpenTuring.Encoding.Pairing.Cantor.unpair n).2
  exact Nat.le_trans (smaller (step (step h))) (Nat.le_trans (smaller (step h)) (smaller h))

def TrieInput (s : Scheduler) (h : TrialHeader) : (Store Nat Reg) :=
  let (valid,left,right) := h.prefix s.incumbent
  (((((s.store.set pl h.selectors).set fr (if h.reverse then right else left)).set lv
    (if h.reverse then left else right)).set dc h.dictionary).set gues
      (markedIf h.proposal (valid = true)))

theorem TrieInput.scratch (s : Scheduler) (h : TrialHeader) : Scratch (TrieInput s h) := by
  refine ⟨?_,?_,?_⟩ <;>
    simp [TrieInput,Scheduler.store,Store.set,np,pl,fr,lv,dc,tmp,gues,tok,expected,u]

theorem run_trialHeader (s : Scheduler) :
    LineRuns [produce,read goal,contextScan,read dc] s.store (TrieInput s (TrialHeader.decode s.pending)) := by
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
      simp [unpaired,produceEffect,Scheduler.store,Store.set,np,pl,fr,tmp,gues,lv,expected,tok,u]
  have setup : Executes (read goal) unpaired .normal loaded :=
    run_read (by simp) (by simp) unpaired clean₁.tokenEmpty clean₁.auxiliaryEmpty
  have clean₂ : Scratch loaded := by
    refine ⟨?_,?_,?_⟩ <;>
      simp [loaded,unpaired,produceEffect,Scheduler.store,Store.set,goal,np,pl,fr,tmp,gues,lv,expected,tok,u]
  have code : loaded goal = 2*h.position+h.reverse.toNat := by
    rw [← h.context_value]
    simp [loaded,unpaired,produceEffect,h,TrialHeader.decode,Scheduler.store,Store.set,goal,np,pl,fr,tmp,gues,lv]
  have context : Executes contextScan loaded .normal compared := run_context _ _ _ clean₂ code
  have clean₃ : Scratch compared := by
    refine ⟨?_,?_,?_⟩ <;>
      simp [compared,contextResult,loaded,unpaired,produceEffect,Scheduler.store,Store.set,
        goal,np,pl,fr,tmp,gues,lv,expected,tok,u]
  have readDict := run_read (target := dc) (by simp) (by simp) compared
    clean₃.tokenEmpty clean₃.auxiliaryEmpty
  have output : ((compared.set pl (OpenTuring.Encoding.Pairing.Cantor.unpair (compared pl)).2).set dc
        (compared dc + (OpenTuring.Encoding.Pairing.Cantor.unpair (compared pl)).1)) = TrieInput s h := by
    funext r
    by_cases q : r = pl <;> by_cases l : r = fr <;> by_cases b : r = lv <;>
      by_cases g : r = gues <;> by_cases d : r = dc <;> by_cases a : r = goal <;>
      simp [TrieInput,compared,contextResult,loaded,unpaired,produceEffect,
        TrialHeader.prefix,h,TrialHeader.decode,Scheduler.store,Store.set,
        q,l,b,g,d,a,goal,np,pl,fr,tmp,gues,lv,dc]
  rw [output] at readDict
  exact .cons proposal (.cons setup (.cons context (.cons readDict .nil)))

theorem run_mainInput (s : Scheduler) :
    LineRuns [ifZeroElseDecrement pl restart,produce,read goal,contextScan,read dc] s.store
      (TrieInput s.begin (TrialHeader.decode s.begin.pending)) := by
  exact .cons (run_begin s) (run_trialHeader s.begin)

end OpenTuring.Equational.SearchProgram
