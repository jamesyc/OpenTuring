module
public import I3_276.Proof.Selector
public import I3_276.Proof.TokenTrial
public import OpenTuring.Calculus.GuardedEquations.Search.TrialInput
public import OpenTuring.Search.NatSentinelScheduler
public import OpenTuring.Machine.Packed
public import OpenTuring.Machine.Simulation

open OpenTuring.Machine.Simulation (Terminates)
@[expose] public section

open OpenTuring.Theory.I3

open OpenTuring

namespace I3_276.Enumeration

open OpenTuring.Encoding.Pairing.Cantor (pair unpair)
open OpenTuring.Calculus.RelationEquations.Guarded.Templates
open OpenTuring.Equational.SearchProgram (TrialHeader)
open TokenTrial (Branch NumericStep Allowed afterA orient words accepted)

def Choice.branch : Choice → Branch
  | .converse => .converse
  | .identity => .identity
  | .assoc => .assoc
  | .stage => .full stage_equation (by simp [TokenTrial.extraRows])
  | .bundle => .full guarded_bundle (by simp [TokenTrial.extraRows])
  | .domain => .full OpenTuring.Calculus.RelationEquations.Guarded.Templates.domain (by simp [TokenTrial.extraRows])
  | .closure => .full domain_closure (by simp [TokenTrial.extraRows])
  | .boolR => .full boolean_right (by simp [TokenTrial.extraRows])
  | .boolL => .full boolean_left (by simp [TokenTrial.extraRows])
  | .seed => .full membership_seed (by simp [TokenTrial.extraRows])

def choose (dict codes : Nat) : Choice × Nat :=
  selectReference unpair (fun value index => decide (value = index)) (fun () => afterA dict) codes

def prefixCode (c : Choice) (tail : Nat) : Nat :=
  c.prefixPath.foldr pair tail

private theorem choice_exists (b : Branch) : ∃ c : Choice, c.branch = b := by
  cases b with
  | converse => exact ⟨.converse,rfl⟩
  | identity => exact ⟨.identity,rfl⟩
  | assoc => exact ⟨.assoc,rfl⟩
  | full e mem =>
    simp only [TokenTrial.extraRows,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨.bundle,rfl⟩
    · exact ⟨.stage,rfl⟩
    · exact ⟨.boolL,rfl⟩
    · exact ⟨.domain,rfl⟩
    · exact ⟨.boolR,rfl⟩
    · exact ⟨.closure,rfl⟩
    · exact ⟨.seed,rfl⟩

theorem choose_prefix (c : Choice) (dict tail : Nat) (ok : Allowed c.branch dict) :
    choose dict (prefixCode c tail) = (c,tail) := by
  cases c <;> simp [prefixCode,Choice.prefixPath,Choice.route,RouteStep.digit,choose,
    selectReference,Except.toOption,referenceTree,selectorDepth,OpenTuring.Compiler.Source.selectArm,
    OpenTuring.Encoding.Pairing.Cantor.unpair_pair,Choice.branch,Allowed] at ok ⊢ <;>
    simp [ok,List.filterMap,RouteStep.digit]

private theorem choose_allowed (dict codes : Nat) : Allowed (choose dict codes).1.branch dict := by
  generalize h : unpair codes = p
  obtain ⟨a,r⟩ := p
  generalize j : unpair r = p
  obtain ⟨b,s⟩ := p
  generalize k : unpair s = p
  obtain ⟨c,t⟩ := p
  rcases a with _|_|_|_|a <;> rcases b with _|_|b <;> cases c <;>
    by_cases af : afterA dict = 0 <;>
    simp [choose,selectReference,Except.toOption,referenceTree,selectorDepth,OpenTuring.Compiler.Source.selectArm,h,j,k,af,Choice.branch,Allowed]

private theorem remainder_le (n : Nat) : (unpair n).2 ≤ n := by
  simpa only [OpenTuring.Encoding.Pairing.Cantor.pair_unpair] using
    OpenTuring.Encoding.Pairing.Cantor.right_le (unpair n).1 (unpair n).2

private theorem choose_tail (dict codes : Nat) : (choose dict codes).2 ≤ codes := by
  have picked :
      referenceTree.run unpair (fun value index => decide (value = index))
        (fun () => afterA dict) selectorDepth codes = .ok (choose dict codes) :=
    referenceTree_run _ _ _ _
  exact OpenTuring.Compiler.Source.SelectorTree.run_tail_le unpair _ _ remainder_le
    (choice := (choose dict codes).1) (tail := (choose dict codes).2) picked

abbrev State := OpenTuring.Search.NatSentinelScheduler.State

abbrev State.begin (s : State) : State := OpenTuring.Search.NatSentinelScheduler.State.begin s 4

def trial (input old : Nat) : Nat × Nat :=
  let h := TrialHeader.decode input
  let (c, tail) := choose h.dictionary h.selectors
  let wordPair := orient h.reverse (words c.branch h.dictionary)
  let marker := if accepted h.position old h.proposal wordPair.1 wordPair.2 then h.proposal else 0
  (marker,tail)

abbrev next := OpenTuring.Search.NatSentinelScheduler.next 4 1 trial

theorem trial_properties (old input : Nat) :
    (trial input old).2 ≤ input ∧
      ((trial input old).1 = 0 ∨ NumericStep old (trial input old).1) := by
  let h := TrialHeader.decode input
  let c := (choose h.dictionary h.selectors).1
  let ts := orient h.reverse (words c.branch h.dictionary)
  have view : trial input old =
      (if accepted h.position old h.proposal ts.1 ts.2 then h.proposal else 0,
       (choose h.dictionary h.selectors).2) := rfl
  rw [view]
  refine ⟨Nat.le_trans (choose_tail ..) (TrialHeader.selectors_le input),?_⟩
  by_cases matched : accepted h.position old h.proposal ts.1 ts.2 = true
  · right
    rw [ite_eq_left matched]
    exact ⟨c.branch,h.reverse,h.dictionary,h.position,choose_allowed ..,matched⟩
  · left
    rw [ite_eq_right matched]

theorem encode_trial {old proposal : Nat} (step : NumericStep old proposal) (tail : Nat) :
    ∃ input, trial input old = (proposal,tail) := by
  obtain ⟨branch,rev,w,pos,ok,match_⟩ := step
  obtain ⟨c,rfl⟩ := choice_exists branch
  let h : TrialHeader := ⟨proposal,2*pos+rev.toNat,w,prefixCode c tail⟩
  have position : h.position = pos := by cases rev <;> simp [h,TrialHeader.position] <;> omega
  have reverse : h.reverse = rev := by cases rev <;> simp [h,TrialHeader.reverse] <;> omega
  refine ⟨h.encode,?_⟩
  simp only [trial,TrialHeader.decode_encode, show h.selectors = prefixCode c tail from rfl,
    show h.dictionary = w from rfl, choose_prefix c w tail ok,position,reverse,
    show h.proposal = proposal from rfl, match_, ↓reduceIte]


open Relation (ReflTransGen)

/-- Blank-initialized search halts precisely on a finite chain of compressed
template trials from D to J. -/
theorem terminates_iff : Terminates next ⟨0,0,0⟩ ↔ ReflTransGen NumericStep 4 1 :=
  OpenTuring.Search.NatSentinelScheduler.terminates_iff (by decide) (by decide)
    (fun old input => (trial_properties old input).1)
    (fun old input => (trial_properties old input).2)
    TokenTrial.no_step_zero encode_trial

theorem nontermination_iff_consistency :
    (¬ Terminates next ⟨0,0,0⟩) ↔ OpenTuring.Theory.I3.ZFCI3Consistent :=
  (not_congr terminates_iff).trans TokenTrial.no_acceptance_iff_consistency

end I3_276.Enumeration
