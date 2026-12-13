module
public import I3_276.Proof.ModelTrialInput
public import I3_276.Search.Registers
public import OpenTuring.Calculus.GuardedEquations.Search.Model.SchedulerCode
public import OpenTuring.Calculus.GuardedEquations.Search.TrialOutput
public import OpenTuring.Search.ModelScheduler
public import OpenTuring.Calibration.Ground.GroundNames

open OpenTuring.Arithmetic.InternalTrace (Chain)
open OpenTuring.Machine.Simulation (Terminates)
@[expose] public section

open OpenTuring

namespace I3_276.ModelScheduler

open OpenTuring.Calculus.RelationEquations OpenTuring.Machine.Packed OpenTuring.Equational OpenTuring.Compiler
open OpenTuring.Equational.SearchProgram (Scheduler schedulerCode schedulerCode_definable trialFlow selectorConst)
open OpenTuring.Search.ModelScheduler (nextIndex pendingInput trialIncumbent)
open OpenTuring.Calibration.TermWords
open OpenTuring.Arithmetic.Machine.SourceWords
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

/-- A program can always halt or finish with a bounded pending word. -/
def Total (program : (Program (Fin 12))) : Prop :=
  ∀ s : Scheduler M, (∃ e : M, program.Runs .halt s.store.code e) ∨
    ∃ p ≤ s.begin.pending, ∃ mark scratchWord : M,
      program.Runs .normal s.store.code (Scheduler.mk s.begin.index p mark scratchWord).store.code

/-- One accurately encoded trial consumes its residual and accepts its proposal. -/
def Exact (program : (Program (Fin 12))) : Prop :=
  ∀ (s : Scheduler M) {input old proposal residual : M},
    Physical.InputMatches input old proposal residual → s.begin.pending = input →
    s.begin.incumbent = old → ∃ scratchWord : M, program.Runs (trialFlow proposal)
      s.store.code (s.finish residual proposal scratchWord).store.code

abbrev Terminates (program : (Program (Fin 12))) (s : M) : Prop :=
  OpenTuring.Search.ModelScheduler.Terminates (program.Runs .normal) (program.Runs .halt) s

private theorem total_rounds {program : (Program (Fin 12))} (total : Total (M := M) program) :
    OpenTuring.Search.ModelScheduler.Total (schedulerCode (M := M)) (program.Runs .normal) (program.Runs .halt) := by
  intro n p g t
  let s : Scheduler M := ⟨n,p,g,t⟩
  by_cases empty : p = 0 <;>
    simpa [s,Scheduler.begin,schedulerCode,nextIndex,pendingInput,empty] using total s

private theorem exact_rounds {program : (Program (Fin 12))} (exactTrial : Exact (M := M) program) :
    OpenTuring.Search.ModelScheduler.Exact schedulerCode (program.Runs .normal) (program.Runs .halt)
      (4 : M) 1 Physical.InputMatches := by
  intro n p g t input old proposal residual matched ready incumbent
  let s : Scheduler M := ⟨n,p,g,t⟩
  have index : s.begin.index = nextIndex n p := by
    by_cases h : p = 0 <;> simp [s,Scheduler.begin,nextIndex,h]
  have input_eq : s.begin.pending = input := by
    by_cases h : p = 0 <;> simpa [s,Scheduler.begin,pendingInput,h] using ready
  have incumbent_eq : s.begin.incumbent = old := by
    by_cases h : p = 0 <;> simpa [s,Scheduler.begin,trialIncumbent,h] using incumbent
  obtain ⟨scratch,run⟩ := exactTrial s matched input_eq incumbent_eq
  by_cases final : proposal = 1
  · refine ⟨(s.finish residual proposal scratch).store.code,?_⟩
    simp only [final,ite_true]
    change program.Runs .halt s.store.code (s.finish residual 1 scratch).store.code
    simpa only [trialFlow,final,ite_true] using run
  · refine ⟨scratch,?_⟩
    simp only [final,ite_false]
    change program.Runs .normal s.store.code
      (Scheduler.mk (nextIndex n p) residual proposal scratch).store.code
    rw [← index]
    simpa only [Scheduler.finish,trialFlow,final,ite_false] using run

theorem terminates_of_trial_chain {program : (Program (Fin 12))} (total : Total (M := M) program)
    (exactTrial : Exact (M := M) program) {a b n : M}
    (start : emitVector a 0 = 4) (last : emitVector b 0 = 1) (chain : Chain Physical.Trial n a b) :
    Terminates program (schedulerCode (0 : M) 0 0 0) := by
  have encoding : 𝚺ᴬ₁-Function₁ (fun x : M => emitVector x 0) := by definability
  exact OpenTuring.Search.ModelScheduler.terminates_of_trial_chain schedulerCode_definable
    (program.runs_definable .normal) (program.runs_definable .halt)
    encoding (total_rounds total) (exact_rounds exactTrial) (fun edge tail => Physical.encode_trial edge tail)
    (by exact_mod_cast (show (4 : Nat) ≠ 1 by decide)) start last chain

private theorem constant_tokens (c : Constant) (tag : Nat)
    (encoding : Encodable.encode (show OpenTuring.Calibration.FilterLanguage.Func 0 from .constant c) = tag) :
    termTokens ((groundAlgebra (M := M)).constant c).val = selectorConst tag := by
  change termTokens (application (.constant c) ![]).val = _
  rw [application_tokens,matrixToVec_nil,flattenTokens_zero]
  change (⟪((0 : Nat) : M),((Encodable.encode
    (show OpenTuring.Calibration.FilterLanguage.Func 0 from .constant c)) : M)⟫ : M) ∷ 0 = _
  rw [encoding]
  rfl

/-- A collapse of the original staged algebra forces termination of any
scheduler program satisfying the two concrete trial execution contracts. -/
theorem terminates_of_selectorCollapse {program : (Program (Fin 12))} (total : Total (M := M) program)
    (exactTrial : Exact (M := M) program)
    (collapsed : (stagedAlgebra (M := M)).constant .D = stagedAlgebra.constant .J) :
    Terminates program (schedulerCode (0 : M) 0 0 0) := by
  obtain ⟨n,chain⟩ := Physical.trial_chain_of_selectorCollapse collapsed
  refine terminates_of_trial_chain total exactTrial ?_ ?_ chain
  · rw [← constant_tokens .D 1 (by decide)]
    exact constD_word
  · rw [← constant_tokens .J 0 (by decide)]
    exact constJ_word

end I3_276.ModelScheduler
