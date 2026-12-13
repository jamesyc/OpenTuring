/- Adapted from cited upstream arithmetic simulation proofs. See OpenTuring/NOTICE.md.
Copyright (c) 2026 Google LLC. Released under Apache 2.0; see OpenTuring/NOTICE.md.
-/
module
public import OpenTuring.RegisterMachine.Renaming
public import OpenTuring.RegisterMachine.ModelArithmetic

/-! Definability and register renaming for model-coded register-machine runs. -/

@[expose] public section
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

namespace OpenTuring.RegisterMachine.ModelReachability
open OpenTuring.FirstOrder
open _root_.FirstOrder _root_.FirstOrder.Language
open OpenTuring.Arithmetic.Model

section RMReachesDefinability

variable {A : Type*} [L_arith.Structure A] (hPA : A ⊨ PA)
include hPA

theorem pa_exists_encodeRMState_iff {R P : ℕ} (u : A) :
    (∃ s : ArithRMState A R P, u = encodeRMStateA A s) ↔
      (∃ pc ∈ List.finRange P, cFstA A u = ofNatA A pc.val) ∧
      iterSndA A R (cSndA A u) = zeroA A := by
  constructor
  · rintro ⟨s, rfl⟩
    refine ⟨⟨s.pc, List.mem_finRange _, ?_⟩, ?_⟩
    · simp [encodeRMStateA, cFstA, pa_cUnpair_cPair hPA]
    · simp only [encodeRMStateA, cSndA, (Prod.ext_iff.mp (pa_cUnpair_cPair hPA _ _)).2]
      exact pa_iterSndA_packFinA hPA s.regs
  · rintro ⟨⟨pc, _, hpc⟩, hsnd⟩
    refine ⟨⟨pc, unpackFinA A R (cSndA A u)⟩, ?_⟩
    have hpack : cSndA A u = packFinA A (unpackFinA A R (cSndA A u)) :=
      (pa_packFinA_unpackFinA_iff hPA (cSndA A u)).mpr hsnd
    unfold encodeRMStateA
    rw [← hpc, ← hpack, pa_cPair_cUnpair hPA]

theorem pa_definable1_exists_encodeRMState {R P : ℕ} :
    FiniteDefinable L_arith A (fun arguments : Fin 1 → A => (fun u => ∃ s : ArithRMState A R P, u = encodeRMStateA A s) (arguments 0)) := by
  refine FiniteDefinable.equiv (fun arguments => (fun u => pa_exists_encodeRMState_iff hPA u) (arguments 0)) ?_
  have hpc : FiniteDefinable L_arith A (fun arguments : Fin 1 → A => (fun u => ∃ pc ∈ List.finRange P, cFstA A u = ofNatA A pc.val) (arguments 0)) :=
    FiniteDefinable.exists_mem (List.finRange P) (fun pc _ =>
      (FiniteDefinableFunction.eq (pa_definableFun1_cFst hPA) (FiniteDefinableFunction.const _)))
  have hsnd : FiniteDefinable L_arith A (fun arguments : Fin 1 → A => ((fun u => iterSndA A R (cSndA A u) = zeroA A)) (arguments 0)) :=
    (FiniteDefinableFunction.eq ((pa_definableFun1_iterSndA hPA R).comp (pa_definableFun1_cSnd hPA)) (FiniteDefinableFunction.const _))
  exact hpc.and hsnd

theorem pa_definable2_arithRMStepCode {R P : ℕ} (prog : OpenTuring.RegisterMachine.Program (Fin R) (Fin P)) :
    FiniteDefinable L_arith A (fun arguments : Fin 2 → A => (ArithRMStepCode A prog) (arguments 0) (arguments 1)) := by
  let r1 : Fin R → A → A := fun i u => unpackFinA A R (cSndA A u) i
  have hr1 : ∀ i : Fin R, FiniteDefinableFunction L_arith A (fun arguments : Fin 1 → A => (r1 i) (arguments 0)) := fun i =>
    (pa_definableFun1_unpackFinA hPA i).comp
      (f := fun z => unpackFinA A R z i) (pa_definableFun1_cSnd hPA)
  have heq : ∀ u₁ u₂ : A, ArithRMStepCode A prog u₁ u₂ ↔
      iterSndA A R (cSndA A u₁) = zeroA A ∧
      iterSndA A R (cSndA A u₂) = zeroA A ∧
      (∃ pc ∈ List.finRange P,
        cFstA A u₁ = ofNatA A pc.val ∧
        match prog pc with
        | .halt => u₂ = u₁
        | .jmp tgt =>
          cFstA A u₂ = ofNatA A tgt.val ∧ ∀ i ∈ List.finRange R, r1 i u₂ = r1 i u₁
        | .inc k nxt =>
          cFstA A u₂ = ofNatA A nxt.val ∧
          r1 k u₂ = succA A (r1 k u₁) ∧
          ∀ i ∈ List.finRange R, i ≠ k → r1 i u₂ = r1 i u₁
        | .decNZ k zNxt nzNxt =>
          (r1 k u₁ = zeroA A ∧ cFstA A u₂ = ofNatA A zNxt.val ∧
            ∀ i ∈ List.finRange R, r1 i u₂ = r1 i u₁) ∨
          (r1 k u₁ = succA A (r1 k u₂) ∧ cFstA A u₂ = ofNatA A nzNxt.val ∧
            ∀ i ∈ List.finRange R, i ≠ k → r1 i u₂ = r1 i u₁)) := by
    intro u₁ u₂
    constructor
    · rintro ⟨s₁, s₂, rfl, rfl, hstep⟩
      have h1 := (pa_exists_encodeRMState_iff hPA (encodeRMStateA A s₁)).mp ⟨s₁, rfl⟩
      have h2 := (pa_exists_encodeRMState_iff hPA (encodeRMStateA A s₂)).mp ⟨s₂, rfl⟩
      have hr1_s1 : ∀ i, r1 i (encodeRMStateA A s₁) = s₁.regs i := fun i => by
        simp [r1, encodeRMStateA, cSndA, pa_cUnpair_cPair hPA, pa_unpackFin_packFin hPA]
      have hr1_s2 : ∀ i, r1 i (encodeRMStateA A s₂) = s₂.regs i := fun i => by
        simp [r1, encodeRMStateA, cSndA, pa_cUnpair_cPair hPA, pa_unpackFin_packFin hPA]
      have hpc1 : cFstA A (encodeRMStateA A s₁) = ofNatA A s₁.pc.val := by
        simp [encodeRMStateA, cFstA, pa_cUnpair_cPair hPA]
      have hpc2 : cFstA A (encodeRMStateA A s₂) = ofNatA A s₂.pc.val := by
        simp [encodeRMStateA, cFstA, pa_cUnpair_cPair hPA]
      refine ⟨h1.2, h2.2, s₁.pc, List.mem_finRange _, hpc1, ?_⟩
      unfold ArithRMStep at hstep
      cases hpi : prog s₁.pc with
      | halt => simp only [hpi] at hstep; subst hstep; rfl
      | jmp tgt =>
        simp only [hpi] at hstep; subst hstep
        exact ⟨hpc2, fun i _ => by rw [hr1_s1, hr1_s2]⟩
      | inc k nxt =>
        simp only [hpi] at hstep; subst hstep
        refine ⟨hpc2, ?_, fun i _ hne => ?_⟩
        · rw [hr1_s1, hr1_s2]; simp
        · rw [hr1_s1, hr1_s2]; simp [hne]
      | decNZ k zNxt nzNxt =>
        simp only [hpi] at hstep
        rcases hstep with ⟨hz, rfl⟩ | ⟨r', hsucc, rfl⟩
        · left; refine ⟨by rw [hr1_s1, hz], hpc2, fun i _ => by rw [hr1_s1, hr1_s2]⟩
        · right
          refine ⟨by rw [hr1_s1, hr1_s2, hsucc]; simp, hpc2, fun i _ hne => ?_⟩
          rw [hr1_s1, hr1_s2]; simp [hne]
    · rintro ⟨hs1, hs2, pc, _, hpc1, hbr⟩
      have hpack1 : cSndA A u₁ = packFinA A (r1 · u₁) := (pa_packFinA_unpackFinA_iff hPA _).mpr hs1
      have hpack2 : cSndA A u₂ = packFinA A (r1 · u₂) := (pa_packFinA_unpackFinA_iff hPA _).mpr hs2
      let s₁ : ArithRMState A R P := ⟨pc, fun i => r1 i u₁⟩
      have hu1 : u₁ = encodeRMStateA A s₁ := by
        unfold encodeRMStateA; rw [← hpc1, ← hpack1, pa_cPair_cUnpair hPA]
      cases hpi : prog pc with
      | halt =>
        simp only [hpi] at hbr
        subst hbr
        exact ⟨s₁, s₁, hu1, hu1, by dsimp only [ArithRMStep, s₁]; rw [hpi]⟩
      | jmp tgt =>
        simp only [hpi] at hbr
        rcases hbr with ⟨hpc2, hregs⟩
        let s₂ : ArithRMState A R P := ⟨tgt, fun i => r1 i u₁⟩
        have hu2 : u₂ = encodeRMStateA A s₂ := by
          have hrf : (fun i => r1 i u₂) = (fun i => r1 i u₁) :=
            funext fun i => hregs i (List.mem_finRange i)
          dsimp only [encodeRMStateA, s₂]
          rw [← hpc2, ← hrf, ← hpack2, pa_cPair_cUnpair hPA]
        exact ⟨s₁, s₂, hu1, hu2, by dsimp only [ArithRMStep, s₁, s₂]; rw [hpi]⟩
      | inc k nxt =>
        simp only [hpi] at hbr
        rcases hbr with ⟨hpc2, hk, hother⟩
        let s₂ : ArithRMState A R P := ⟨nxt, OpenTuring.Store.set (fun i => r1 i u₁) k (succA A (r1 k u₁))⟩
        have hu2 : u₂ = encodeRMStateA A s₂ := by
          have hrf : (fun i => r1 i u₂) = s₂.regs := by
            funext i
            by_cases hi : i = k
            · subst hi; simp [s₂, hk]
            · simp [s₂, hi, hother i (List.mem_finRange i) hi]
          dsimp only [encodeRMStateA]
          rw [← hpc2, ← hrf, ← hpack2, pa_cPair_cUnpair hPA]
        exact ⟨s₁, s₂, hu1, hu2, by dsimp only [ArithRMStep, s₁, s₂]; rw [hpi]⟩
      | decNZ k zNxt nzNxt =>
        simp only [hpi] at hbr
        rcases hbr with ⟨hz, hpc2, hregs⟩ | ⟨hsucc, hpc2, hother⟩
        · let s₂ : ArithRMState A R P := ⟨zNxt, fun i => r1 i u₁⟩
          have hu2 : u₂ = encodeRMStateA A s₂ := by
            have hrf : (fun i => r1 i u₂) = s₂.regs := funext fun i => hregs i (List.mem_finRange i)
            dsimp only [encodeRMStateA]
            rw [← hpc2, ← hrf, ← hpack2, pa_cPair_cUnpair hPA]
          refine ⟨s₁, s₂, hu1, hu2, ?_⟩
          dsimp only [ArithRMStep, s₁, s₂]; rw [hpi]; exact Or.inl ⟨hz, rfl⟩
        · let s₂ : ArithRMState A R P := ⟨nzNxt, OpenTuring.Store.set (fun i => r1 i u₁) k (r1 k u₂)⟩
          have hu2 : u₂ = encodeRMStateA A s₂ := by
            have hrf : (fun i => r1 i u₂) = s₂.regs := by
              funext i
              by_cases hi : i = k
              · subst hi; simp [s₂]
              · simp [s₂, hi, hother i (List.mem_finRange i) hi]
            dsimp only [encodeRMStateA]
            rw [← hpc2, ← hrf, ← hpack2, pa_cPair_cUnpair hPA]
          refine ⟨s₁, s₂, hu1, hu2, ?_⟩
          dsimp only [ArithRMStep, s₁, s₂]; rw [hpi]; exact Or.inr ⟨r1 k u₂, hsucc, rfl⟩
  refine FiniteDefinable.equiv (fun arguments => (fun u₁ u₂ => heq u₁ u₂) (arguments 0) (arguments 1)) ?_
  have hs1 : FiniteDefinable L_arith A (fun arguments : Fin 2 → A => ((fun u₁ _ => iterSndA A R (cSndA A u₁) = zeroA A)) (arguments 0) (arguments 1)) :=
    FiniteDefinable.reindex ![0] ((FiniteDefinableFunction.eq ((pa_definableFun1_iterSndA hPA R).comp (pa_definableFun1_cSnd hPA)) (FiniteDefinableFunction.const _)))
  have hs2 : FiniteDefinable L_arith A (fun arguments : Fin 2 → A => ((fun _ u₂ => iterSndA A R (cSndA A u₂) = zeroA A)) (arguments 0) (arguments 1)) :=
    FiniteDefinable.reindex ![1] ((FiniteDefinableFunction.eq ((pa_definableFun1_iterSndA hPA R).comp (pa_definableFun1_cSnd hPA)) (FiniteDefinableFunction.const _)))
  refine hs1.and (hs2.and ?_)
  refine FiniteDefinable.exists_mem (List.finRange P) (fun pc _ => ?_)
  have hpc1 : FiniteDefinable L_arith A (fun arguments : Fin 2 → A => (fun u₁ _ => cFstA A u₁ = ofNatA A pc.val) (arguments 0) (arguments 1)) :=
    FiniteDefinable.reindex ![0] ((FiniteDefinableFunction.eq (pa_definableFun1_cFst hPA) (FiniteDefinableFunction.const _)))
  refine hpc1.and ?_
  have heqRegs : FiniteDefinable L_arith A (fun arguments : Fin 2 → A => (fun u₁ u₂ => ∀ i ∈ List.finRange R, r1 i u₂ = r1 i u₁) (arguments 0) (arguments 1)) :=
    FiniteDefinable.forall_mem (List.finRange R) (fun i _ =>
      (FiniteDefinableFunction.eq (FiniteDefinableFunction.reindex ![1] (hr1 i)) (FiniteDefinableFunction.reindex ![0] (hr1 i))))
  cases hpi : prog pc with
  | halt => exact (FiniteDefinableFunction.eq (FiniteDefinableFunction.proj 1) (FiniteDefinableFunction.proj 0))
  | jmp tgt =>
    have hpc2 : FiniteDefinable L_arith A (fun arguments : Fin 2 → A => (fun _ u₂ => cFstA A u₂ = ofNatA A tgt.val) (arguments 0) (arguments 1)) :=
      FiniteDefinable.reindex ![1] ((FiniteDefinableFunction.eq (pa_definableFun1_cFst hPA) (FiniteDefinableFunction.const _)))
    exact hpc2.and heqRegs
  | inc k nxt =>
    have hpc2 : FiniteDefinable L_arith A (fun arguments : Fin 2 → A => (fun _ u₂ => cFstA A u₂ = ofNatA A nxt.val) (arguments 0) (arguments 1)) :=
      FiniteDefinable.reindex ![1] ((FiniteDefinableFunction.eq (pa_definableFun1_cFst hPA) (FiniteDefinableFunction.const _)))
    have hk : FiniteDefinable L_arith A (fun arguments : Fin 2 → A => ((fun u₁ u₂ => r1 k u₂ = succA A (r1 k u₁))) (arguments 0) (arguments 1)) :=
      (FiniteDefinableFunction.eq (FiniteDefinableFunction.reindex ![1] (hr1 k)) (FiniteDefinableFunction.reindex ![0] (definable_succ.comp (hr1 k))))
    have hother : FiniteDefinable L_arith A (fun arguments : Fin 2 → A => (fun u₁ u₂ => ∀ i ∈ List.finRange R, i ≠ k → r1 i u₂ = r1 i u₁) (arguments 0) (arguments 1)) :=
      FiniteDefinable.forall_mem (List.finRange R) (fun i _ =>
        (FiniteDefinable.const (i ≠ k)).imp
          ((FiniteDefinableFunction.eq (FiniteDefinableFunction.reindex ![1] (hr1 i)) (FiniteDefinableFunction.reindex ![0] (hr1 i)))))
    exact hpc2.and (hk.and hother)
  | decNZ k zNxt nzNxt =>
    have hz : FiniteDefinable L_arith A (fun arguments : Fin 2 → A => (fun u₁ _ => r1 k u₁ = zeroA A) (arguments 0) (arguments 1)) :=
      FiniteDefinable.reindex ![0] ((FiniteDefinableFunction.eq (hr1 k) (FiniteDefinableFunction.const _)))
    have hpcZ : FiniteDefinable L_arith A (fun arguments : Fin 2 → A => (fun _ u₂ => cFstA A u₂ = ofNatA A zNxt.val) (arguments 0) (arguments 1)) :=
      FiniteDefinable.reindex ![1] ((FiniteDefinableFunction.eq (pa_definableFun1_cFst hPA) (FiniteDefinableFunction.const _)))
    have hsucc : FiniteDefinable L_arith A (fun arguments : Fin 2 → A => ((fun u₁ u₂ => r1 k u₁ = succA A (r1 k u₂))) (arguments 0) (arguments 1)) :=
      (FiniteDefinableFunction.eq (FiniteDefinableFunction.reindex ![0] (hr1 k)) (FiniteDefinableFunction.reindex ![1] (definable_succ.comp (hr1 k))))
    have hpcNZ : FiniteDefinable L_arith A (fun arguments : Fin 2 → A => (fun _ u₂ => cFstA A u₂ = ofNatA A nzNxt.val) (arguments 0) (arguments 1)) :=
      FiniteDefinable.reindex ![1] ((FiniteDefinableFunction.eq (pa_definableFun1_cFst hPA) (FiniteDefinableFunction.const _)))
    have hother : FiniteDefinable L_arith A (fun arguments : Fin 2 → A => (fun u₁ u₂ => ∀ i ∈ List.finRange R, i ≠ k → r1 i u₂ = r1 i u₁) (arguments 0) (arguments 1)) :=
      FiniteDefinable.forall_mem (List.finRange R) (fun i _ =>
        (FiniteDefinable.const (i ≠ k)).imp
          ((FiniteDefinableFunction.eq (FiniteDefinableFunction.reindex ![1] (hr1 i)) (FiniteDefinableFunction.reindex ![0] (hr1 i)))))
    exact (hz.and (hpcZ.and heqRegs)).or (hsucc.and (hpcNZ.and hother))

omit hPA in
def ArithRMReachesExistsCode (A : Type*) [L_arith.Structure A] {R P : ℕ}
    (prog : OpenTuring.RegisterMachine.Program (Fin R) (Fin P)) (u₁ u₂ : A) : Prop :=
  ∃ (s₁ s₂ : ArithRMState A R P) (len a b : A),
    u₁ = encodeRMStateA A s₁ ∧ u₂ = encodeRMStateA A s₂ ∧ ArithRMReaches A prog len a b s₁ s₂

theorem pa_definable2_arithRMReachesExists {R P : ℕ}
    (prog : OpenTuring.RegisterMachine.Program (Fin R) (Fin P)) :
    FiniteDefinable L_arith A (fun xs : Fin 2 → A => ArithRMReachesExistsCode A prog (xs 0) (xs 1)) := by
  let Trace := fun start finish len a b : A =>
    betaA A a b (zeroA A) = start ∧
    (∀ i : A, ltA A i len → ArithRMStepCode A prog (betaA A a b i) (betaA A a b (succA A i))) ∧
    betaA A a b len = finish
  have htrace : FiniteDefinable L_arith A (fun xs : Fin 2 → A =>
      ∃ len a b : A, Trace (xs 0) (xs 1) len a b) := by
    apply FiniteDefinable.ex (R := fun (xs : Fin 2 → A) len =>
      ∃ a b : A, Trace (xs 0) (xs 1) len a b)
    apply FiniteDefinable.ex (R := fun (xs : Fin 3 → A) a =>
      ∃ b : A, Trace (xs 0) (xs 1) (xs 2) a b)
    apply FiniteDefinable.ex (R := fun (xs : Fin 4 → A) b =>
      Trace (xs 0) (xs 1) (xs 2) (xs 3) b)
    change FiniteDefinable L_arith A (fun xs : Fin 5 → A =>
      betaA A (xs 3) (xs 4) (zeroA A) = xs 0 ∧
      (∀ i : A, ltA A i (xs 2) → ArithRMStepCode A prog
        (betaA A (xs 3) (xs 4) i) (betaA A (xs 3) (xs 4) (succA A i))) ∧
      betaA A (xs 3) (xs 4) (xs 2) = xs 1)
    apply FiniteDefinable.and
    · exact (pa_definable_beta hPA (.proj 3) (.proj 4) (.const (zeroA A))).eq (.proj 0)
    · apply FiniteDefinable.and
      · apply FiniteDefinable.all (R := fun (xs : Fin 5 → A) i =>
          ltA A i (xs 2) → ArithRMStepCode A prog
            (betaA A (xs 3) (xs 4) i) (betaA A (xs 3) (xs 4) (succA A i)))
        exact (definable_lt.app₂ (.proj 5) (.proj 2)).imp
          ((pa_definable2_arithRMStepCode hPA prog).app₂
            (pa_definable_beta hPA (.proj 3) (.proj 4) (.proj 5))
            (pa_definable_beta hPA (.proj 3) (.proj 4) (definable_succ.comp (.proj 5))))
      · exact (pa_definable_beta hPA (.proj 3) (.proj 4) (.proj 2)).eq (.proj 1)
  have hstate := pa_definable1_exists_encodeRMState (R := R) (P := P) hPA
  refine FiniteDefinable.equiv (fun xs => ?_)
    ((hstate.reindex ![0]).and ((hstate.reindex ![1]).and htrace))
  constructor
  · rintro ⟨s₁, s₂, len, a, b, hu1, hu2, h0, hsteps, hk⟩
    exact ⟨⟨s₁, hu1⟩, ⟨s₂, hu2⟩, len, a, b, h0.trans hu1.symm, hsteps, hk.trans hu2.symm⟩
  · rintro ⟨⟨s₁, hu1⟩, ⟨s₂, hu2⟩, len, a, b, h0, hsteps, hk⟩
    exact ⟨s₁, s₂, len, a, b, hu1, hu2, h0.trans hu1, hsteps, hk.trans hu2⟩

end RMReachesDefinability

/-- Transport arithmetic registers across an equivalence, retaining the control label. -/
def permuteState {A : Type*} {R S P : Nat} (e : Fin R ≃ Fin S)
    (s : ArithRMState A R P) : ArithRMState A S P :=
  ⟨s.pc, s.regs ∘ e.symm⟩

private theorem permute_update {A : Type*} {R S : Nat} (e : Fin R ≃ Fin S)
    (regs : Fin R → A) (r : Fin R) (v : A) :
    OpenTuring.Store.set regs r v ∘ e.symm =
      OpenTuring.Store.set (regs ∘ e.symm) (e r) v :=
  OpenTuring.Store.set_comp regs e.symm r (e r) v (fun _ => e.symm_apply_eq)

theorem permute_arithmetic_step {A : Type*} [L_arith.Structure A] {R S P : Nat}
    (e : Fin R ≃ Fin S) (p : Program (Fin R) (Fin P))
    {s t : ArithRMState A R P}
    (edge : ArithRMStep A p s t) :
    ArithRMStep A (p.rename e (Equiv.refl (Fin P)))
      (permuteState e s) (permuteState e t) := by
  cases read : p s.pc with
  | halt =>
    have same : t = s := by simpa only [ArithRMStep, read] using edge
    subst t
    simp [ArithRMStep, Program.rename, permuteState, read, Instruction.map]
  | jmp dst =>
    simp only [ArithRMStep, read] at edge
    subst t
    simp [ArithRMStep, Program.rename, permuteState, read, Instruction.map]
  | inc r dst =>
    simp only [ArithRMStep, read] at edge
    subst t
    simp [ArithRMStep, Program.rename, permuteState, read, Instruction.map, permute_update]
  | decNZ r z dst =>
    simp only [ArithRMStep, read] at edge
    rcases edge with ⟨empty, rfl⟩ | ⟨value, eq, rfl⟩
    · simp [ArithRMStep, Program.rename, permuteState, read, Instruction.map, empty]
    · simp only [ArithRMStep, Program.rename, permuteState, read, Instruction.map,
        Equiv.refl_symm, Equiv.refl_apply, Function.comp_apply,
        Equiv.symm_apply_apply]
      exact Or.inr ⟨value, eq, by simp [permute_update]⟩

end OpenTuring.RegisterMachine.ModelReachability
