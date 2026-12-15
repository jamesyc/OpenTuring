module

public import OpenTuring.RegisterMachine.ModelDefinability
public import OpenTuring.Arithmetic.Model.BinaryHistory.Reach

/-! Forward simulation of model-coded register halting through a definable frame. -/

@[expose] public section
namespace OpenTuring.RegisterMachine.ModelSimulation

open _root_.FirstOrder _root_.FirstOrder.Language
open OpenTuring.Arithmetic.Model OpenTuring.Arithmetic.Model.BinaryHistory
open OpenTuring.RegisterMachine.ModelDefinability
open OpenTuring.Machine.Binary.Terminal

variable {A : Type} [L_arith.Structure A] {R P N : Nat}

def EncodedFrame (frame : ArithRMState A R P → A → Prop) (u z : A) : Prop :=
  ∃ s, u = encodeRMStateA A s ∧ frame s z

variable (hPA : A ⊨ PA)
include hPA

/-- Construct the coded frame predicate from finitely many counter labels and
definable predicates on the decoded registers. -/
theorem encodedFrame_defined (frame : ArithRMState A R P → A → Prop)
    (defined : ∀ pc, Definable2 A (fun u z =>
      frame ⟨pc, unpackFinA A R (cSndA A u)⟩ z)) :
    Definable2 A (EncodedFrame frame) := by
  have characterization (u z : A) : EncodedFrame frame u z ↔
      iterSndA A R (cSndA A u) = zeroA A ∧
      ∃ pc ∈ List.finRange P, cFstA A u = ofNatA A pc.val ∧
        frame ⟨pc, unpackFinA A R (cSndA A u)⟩ z := by
    constructor
    · rintro ⟨s, rfl, represented⟩
      refine ⟨?_, s.pc, List.mem_finRange _, ?_, ?_⟩
      · simp only [encodeRMStateA, cSndA, pa_cUnpair_cPair hPA]
        exact pa_iterSndA_packFinA hPA s.regs
      · simp only [encodeRMStateA, cFstA, pa_cUnpair_cPair hPA]
      · simpa only [encodeRMStateA, cSndA, pa_cUnpair_cPair hPA,
          pa_unpackFin_packFin hPA] using represented
    · rintro ⟨terminated, pc, _, label, represented⟩
      have packed := (pa_packFinA_unpackFinA_iff hPA (cSndA A u)).mpr terminated
      refine ⟨⟨pc, unpackFinA A R (cSndA A u)⟩, ?_, represented⟩
      simp only [encodeRMStateA]
      rw [← label, ← packed, pa_cPair_cUnpair hPA]
  refine Definable2.equiv characterization ?_
  have terminated : Definable2 A (fun u _ => iterSndA A R (cSndA A u) = zeroA A) :=
    Definable2.of_left (Definable1.eq_const_right
      ((pa_definableFun1_iterSndA hPA R).comp (pa_definableFun1_cSnd hPA)))
  refine terminated.and (definable2_exists_mem (List.finRange P)
    (R := fun pc u z => cFstA A u = ofNatA A pc.val ∧
      frame ⟨pc, unpackFinA A R (cSndA A u)⟩ z) (fun pc _ => ?_))
  have label : Definable2 A (fun u _ => cFstA A u = ofNatA A pc.val) :=
    Definable2.of_left (Definable1.eq_const_right (pa_definableFun1_cFst hPA))
  exact label.and (defined pc)

/-- Lift a coded register halting history through a definable frame using
only weak reachability. Forward lifting need not move at every source step. -/
theorem halts_of_register_halts
    {program : Program (Fin R) (Fin P)} {machine : TM N}
    {frame : ArithRMState A R P → A → Prop}
    (defined : Definable2 A (EncodedFrame frame))
    (step : ∀ {s t z}, frame s z → program s.pc ≠ .halt → ArithRMStep A program s t →
      ∃ z', ArithReach A machine z z' ∧ frame t z')
    (halt : ∀ {s z}, frame s z → program s.pc = .halt → ArithHaltsFrom A machine z)
    {s₀ : ArithRMState A R P} {z₀ : A} (represented : frame s₀ z₀)
    (halting : ArithRMHalts A program s₀) : ArithHaltsFrom A machine z₀ := by
  obtain ⟨k, a, b, terminal, ⟨atZero, steps, atLast⟩, stopped⟩ := halting
  have haltsDefined : Definable1 A (ArithHaltsFrom A machine) :=
    Definable1.ex ((pa_definable2_arithReach hPA machine).and
      (Definable2.of_right (Definable1.eq_const_right (pa_definableFun1_cFst hPA))))
  let predicate : A → Prop := fun d =>
    ∀ w : A, addA A (cFstA A w) d = k →
      betaA A a b (cFstA A w) = cFstA A (cSndA A w) →
      EncodedFrame frame (cFstA A (cSndA A w)) (cSndA A (cSndA A w)) →
      ArithHaltsFrom A machine (cSndA A (cSndA A w))
  have predicateDefined : Definable1 A predicate := by
    refine Definable1.all ?_
    have fi : DefinableFun1 A (cFstA A) := pa_definableFun1_cFst hPA
    have fu : DefinableFun1 A (fun w => cFstA A (cSndA A w)) :=
      (pa_definableFun1_cFst hPA).comp (pa_definableFun1_cSnd hPA)
    have fz : DefinableFun1 A (fun w => cSndA A (cSndA A w)) :=
      (pa_definableFun1_cSnd hPA).comp (pa_definableFun1_cSnd hPA)
    have betaDefined : DefinableFun1 A (fun w => betaA A a b (cFstA A w)) :=
      (DefinableFun1.beta hPA a b).comp fi
    exact (Definable2.eq_fun2
      (DefinableFun2.app2 DefinableFun2.add (DefinableFun2.comp_right fi) DefinableFun2.fst)
      (DefinableFun2.const k)).imp
      ((Definable2.of_right (Definable1.eq_funs betaDefined fu)).imp
        ((Definable2.of_right (Definable1.comp2 defined fu fz)).imp
          (Definable2.of_right (Definable1.comp_fun haltsDefined fz))))
  have all : ∀ d, predicate d := by
    refine pa_induction hPA predicateDefined ?_ ?_
    · rintro w budget atCurrent ⟨s, encoded, physical⟩
      have atEnd : cFstA A w = k := by
        simpa only [(basicLaws_of_model hPA).add_zero] using budget
      rw [atEnd, atLast] at atCurrent
      have same := pa_encodeRMState_inj hPA (atCurrent.trans encoded).symm
      subst s
      exact halt physical stopped
    · rintro d ih w budget atCurrent ⟨s, encoded, physical⟩
      by_cases stoppedHere : program s.pc = .halt
      · exact halt physical stoppedHere
      · have before : ltA A (cFstA A w) k :=
          ⟨d, by simpa only [(basicLaws_of_model hPA).add_succ] using budget⟩
        obtain ⟨s₁, s₂, firstCode, nextCode, edge⟩ := steps (cFstA A w) before
        have same : s₁ = s := pa_encodeRMState_inj hPA
          (firstCode.symm.trans (atCurrent.trans encoded))
        subst s₁
        obtain ⟨z', reached, nextFrame⟩ := step physical stoppedHere edge
        let w' := cPairA A (succA A (cFstA A w)) (cPairA A (encodeRMStateA A s₂) z')
        have nextBudget : addA A (cFstA A w') d = k := by
          simp only [w', cFstA, pa_cUnpair_cPair hPA, pa_succ_add hPA,
            ← (basicLaws_of_model hPA).add_succ]
          exact budget
        have nextAt : betaA A a b (cFstA A w') = cFstA A (cSndA A w') := by
          simp only [w', cFstA, cSndA, pa_cUnpair_cPair hPA]
          exact nextCode
        have nextRep : EncodedFrame frame (cFstA A (cSndA A w')) (cSndA A (cSndA A w')) := by
          simp only [w', cFstA, cSndA, pa_cUnpair_cPair hPA]
          exact ⟨s₂, rfl, nextFrame⟩
        have nextHalts : ArithHaltsFrom A machine z' := by
          simpa only [w', cSndA, pa_cUnpair_cPair hPA] using ih w' nextBudget nextAt nextRep
        exact arithHaltsFrom_of_reach hPA reached nextHalts
  let initial := cPairA A (zeroA A) (cPairA A (encodeRMStateA A s₀) z₀)
  have initialBudget : addA A (cFstA A initial) k = k := by
    simp only [initial, cFstA, pa_cUnpair_cPair hPA, pa_zero_add hPA]
  have initialAt : betaA A a b (cFstA A initial) = cFstA A (cSndA A initial) := by
    simpa only [initial, cFstA, cSndA, pa_cUnpair_cPair hPA] using atZero
  have initialFrame : EncodedFrame frame (cFstA A (cSndA A initial))
      (cSndA A (cSndA A initial)) := by
    simp only [initial, cFstA, cSndA, pa_cUnpair_cPair hPA]
    exact ⟨s₀, rfl, represented⟩
  simpa only [initial, cSndA, pa_cUnpair_cPair hPA] using all k initial initialBudget initialAt initialFrame

end OpenTuring.RegisterMachine.ModelSimulation
