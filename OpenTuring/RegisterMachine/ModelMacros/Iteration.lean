module

public import OpenTuring.RegisterMachine.ModelMacros
public import OpenTuring.Arithmetic.Model.Iteration

/-! Internal iteration of verified register macro continuations.

This connects a definable arithmetic source function to register-machine
histories. The source time and native macro lengths range over the full PA
model. Adjacent native frames are distinct and live, which supplies the
strict budget decrease needed for reflection.
-/

@[expose] public section
namespace OpenTuring.RegisterMachine.ModelMacros

open _root_.FirstOrder _root_.FirstOrder.Language
open OpenTuring.FirstOrder OpenTuring.Arithmetic.Model
open OpenTuring.Arithmetic.Model.Iteration
open OpenTuring.RegisterMachine.ModelTransfer OpenTuring.RegisterMachine.ModelDefinability

variable {A : Type} [L_arith.Structure A] {R P : Nat}

def IterationHalts (next : A → A) (terminal : A → Prop) (first : A) : Prop :=
  ∃ length last, Iterates next length first last ∧ terminal last

structure IterationSimulation (program : Program (Fin R) (Fin P))
    (next : A → A) (terminal : A → Prop) (native : A → ArithRMState A R P) : Prop where
  next_defined : DefinableFun1 A next
  terminal_defined : Definable1 A terminal
  native_defined : DefinableFun1 A (fun code => encodeRMStateA A (native code))
  advance : ∀ code, ¬terminal code → Continuation program (native code) (native (next code))
  progress : ∀ code, ¬terminal code → native code ≠ native (next code)
  live : ∀ code, program (native code).pc ≠ .halt
  halt : ∀ code, terminal code → ArithRMHalts A program (native code)

variable (hPA : A ⊨ PA)
include hPA

theorem iterationHalts_defined {next : A → A} {terminal : A → Prop}
    (dn : DefinableFun1 A next) (dt : Definable1 A terminal) :
    Definable1 A (IterationHalts next terminal) := by
  apply FiniteDefinable.ex (R := fun (xs : Fin 1 → A) length =>
    ∃ last, Iterates next length (xs 0) last ∧ terminal last)
  apply FiniteDefinable.ex
  exact (Iteration.defined hPA dn (.proj 1) (.proj 0) (.proj 2)).and (dt.reindex ![2])

variable {program : Program (Fin R) (Fin P)} {next : A → A} {terminal : A → Prop}
variable {native : A → ArithRMState A R P}

private theorem code_halting_iff (code : A) :
    ArithRMHaltsCode A program (encodeRMStateA A (native code)) ↔
      ArithRMHalts A program (native code) := by
  constructor
  · rintro ⟨s, equal, halted⟩
    rw [pa_encodeRMState_inj hPA equal]
    exact halted
  · exact fun halted => ⟨native code, rfl, halted⟩

/-- A source iteration ending at its alarm yields an actual internal register halt. -/
theorem IterationSimulation.native_halts_of_iteration
    (simulation : IterationSimulation program next terminal native)
    {first : A} (halting : IterationHalts next terminal first) :
    ArithRMHalts A program (native first) := by
  obtain ⟨k, last, ⟨a, b, atZero, edges, atLast⟩, stopped⟩ := halting
  let predicate : A → Prop := fun remaining =>
    ∀ index, addA A index remaining = k →
      ArithRMHaltsCode A program (encodeRMStateA A (native (betaA A a b index)))
  have nativeHaltDefined : Definable1 A (fun code =>
      ArithRMHaltsCode A program (encodeRMStateA A (native code))) :=
    Definable1.comp_fun (pa_definable1_arithRMHaltsCode hPA program) simulation.native_defined
  have predicateDefined : Definable1 A predicate := by
    apply Definable1.all
    exact (Definable2.eq_fun2
      (DefinableFun2.app2 DefinableFun2.add DefinableFun2.snd DefinableFun2.fst)
      (DefinableFun2.const k)).imp
      (Definable2.of_right (Definable1.comp_fun nativeHaltDefined (DefinableFun1.beta hPA a b)))
  have all : ∀ remaining, predicate remaining := by
    refine pa_induction hPA predicateDefined ?_ ?_
    · intro index budget
      have atEnd : index = k := by
        simpa only [(basicLaws_of_model hPA).add_zero] using budget
      rw [atEnd, atLast]
      exact (code_halting_iff hPA _).mpr (simulation.halt last stopped)
    · intro remaining ih index budget
      by_cases stoppedHere : terminal (betaA A a b index)
      · exact (code_halting_iff hPA _).mpr (simulation.halt _ stoppedHere)
      · have before : ltA A index k :=
          ⟨remaining, by simpa only [(basicLaws_of_model hPA).add_succ] using budget⟩
        have nextBudget : addA A (succA A index) remaining = k := by
          rw [pa_succ_add hPA, ← (basicLaws_of_model hPA).add_succ]
          exact budget
        have nextHalts := (code_halting_iff hPA _).mp (ih (succA A index) nextBudget)
        rw [edges index before] at nextHalts
        exact (code_halting_iff hPA _).mpr ((simulation.advance _ stoppedHere).mpr nextHalts)
  have atStart := all k (zeroA A) (pa_zero_add hPA k)
  rw [atZero] at atStart
  exact (code_halting_iff hPA _).mp atStart

/-- A register halting history must cross a source alarm after internally
finitely many macro steps. This uses actual native macro traces. -/
theorem IterationSimulation.iteration_halts_of_native
    (simulation : IterationSimulation program next terminal native)
    {first : A} (halting : ArithRMHalts A program (native first)) :
    IterationHalts next terminal first := by
  obtain ⟨k, a, b, last, trace, stopped⟩ := halting
  let predicate : A → Prop := fun remaining =>
    ∀ packed, addA A (cFstA A packed) remaining = k →
      betaA A a b (cFstA A packed) = encodeRMStateA A (native (cSndA A packed)) →
      IterationHalts next terminal (cSndA A packed)
  have predicateDefined : Definable1 A predicate := by
    apply Definable1.all
    have time := pa_definableFun1_cFst hPA
    have code := pa_definableFun1_cSnd hPA
    have betaDefined : DefinableFun1 A (fun packed => betaA A a b (cFstA A packed)) :=
      (DefinableFun1.beta hPA a b).comp time
    have nativeDefined : DefinableFun1 A (fun packed => encodeRMStateA A (native (cSndA A packed))) :=
      simulation.native_defined.comp code
    exact (Definable2.eq_fun2
      (DefinableFun2.app2 DefinableFun2.add (DefinableFun2.comp_right time) DefinableFun2.fst)
      (DefinableFun2.const k)).imp
      ((Definable2.of_right (Definable1.eq_funs betaDefined nativeDefined)).imp
        (Definable2.of_right (Definable1.comp_fun
          (iterationHalts_defined hPA simulation.next_defined simulation.terminal_defined) code)))
  have all : ∀ remaining, predicate remaining := by
    refine pa_strong_induction hPA predicateDefined ?_
    intro remaining ih packed budget atCurrent
    by_cases stoppedHere : terminal (cSndA A packed)
    · exact ⟨zeroA A, cSndA A packed, Iteration.zero hPA _, stoppedHere⟩
    · obtain ⟨elapsed, macroA, macroB, macroTrace⟩ := (simulation.advance _ stoppedHere).reaches
      obtain ⟨remaining', nextBudget, nextAt, smaller⟩ :=
        arithRMReaches_advance_nonhalted hPA trace stopped budget atCurrent macroTrace
          (simulation.live _) (simulation.progress _ stoppedHere)
      let nextPacked := cPairA A (addA A (cFstA A packed) elapsed) (next (cSndA A packed))
      have nextTime : cFstA A nextPacked = addA A (cFstA A packed) elapsed := by
        simp only [nextPacked, cFstA, pa_cUnpair_cPair hPA]
      have nextCode : cSndA A nextPacked = next (cSndA A packed) := by
        simp only [nextPacked, cSndA, pa_cUnpair_cPair hPA]
      obtain ⟨count, final, rest, alarm⟩ := ih remaining' smaller nextPacked
        (by rwa [nextTime]) (by rwa [nextTime, nextCode])
      rw [nextCode] at rest
      have edge : Iterates next (ofNatA A 1) (cSndA A packed) (next (cSndA A packed)) :=
        OpenTuring.Arithmetic.BetaTraces.single hPA rfl
      exact ⟨addA A (ofNatA A 1) count, final, Iteration.trans hPA edge rest, alarm⟩
  let initial := cPairA A (zeroA A) first
  have atStart := all k initial
    (by simp only [initial, cFstA, pa_cUnpair_cPair hPA, pa_zero_add hPA])
    (by simp only [initial, cFstA, cSndA, pa_cUnpair_cPair hPA]; exact trace.1)
  simpa only [initial, cSndA, pa_cUnpair_cPair hPA] using atStart

theorem IterationSimulation.halts_iff
    (simulation : IterationSimulation program next terminal native) (first : A) :
    ArithRMHalts A program (native first) ↔ IterationHalts next terminal first :=
  ⟨simulation.iteration_halts_of_native hPA, simulation.native_halts_of_iteration hPA⟩

end OpenTuring.RegisterMachine.ModelMacros
