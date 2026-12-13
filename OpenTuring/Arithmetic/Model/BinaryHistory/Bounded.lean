module
public import OpenTuring.Arithmetic.Model.BinaryHistory.Progress

/-! Standard numerical bounds on model-internal machine histories. -/

@[expose] public section
namespace OpenTuring.Arithmetic.Model.BinaryHistory

open _root_.FirstOrder _root_.FirstOrder.Language
open OpenTuring.Machine.Binary.Terminal
open ArithBoot

theorem realize_haltsWithin {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA)
    {N : Nat} [NeZero N] (M : TM N) (b : Nat) :
    (A ⊨ haltsWithin M b) ↔
      ∃ k a c : A, ltA A k (ofNatA A (b+1)) ∧ IsHaltingHistoryA A M k a c := by
  simp only [Sentence.Realize, Formula.Realize, haltsWithin, BoundedFormula.realize_ex,
    BoundedFormula.realize_inf, realize_haltingHistoryAt hPA, realize_fLt, realize_numTerm,
    bvarA, Term.realize_var, Sum.elim_inr, Fin.snoc, Fin.val_zero]
  tauto

variable {A : Type} [L_arith.Structure A] (pa : A ⊨ PA) {N : Nat} [NeZero N]
include pa

/-- Agreement at a standard index, even if the full trace has nonstandard length. -/
theorem standard_prefix {M : TM N} {k a c z : A}
    (run : ArithReachesA A M k a c (initZConfigA A) z) (i : Nat)
    (le : leA A (ofNatA A i) k) :
    betaA A a c (ofNatA A i) = ofNatA A (zConfigToNat (M.zsteps i ZConfig.init)) := by
  induction i with
  | zero =>
    rw [ofNat_zero_eq, run.1, show M.zsteps 0 ZConfig.init = ZConfig.init from rfl,
      zConfigToNat_init]
    simp only [initZConfigA, pa_ofNat_cPair pa, ← ofNat_zero_eq]
    rfl
  | succ i ih =>
    have lt := pa_lt_of_lt_of_le pa ((pa_ofNat_lt_iff pa).mpr (Nat.lt_succ_self i)) le
    have next := run.2.1 _ lt
    rw [ih ((pa_lt_iff_le_and_ne pa).mp lt).1, ← pa_ofNat_succ] at next
    rw [TM.zsteps_succ']
    exact arithStepA_det pa next (zstep_arithStepA pa M _)

omit [NeZero N] in
/-- The state marker of the terminal machine agrees with the coded halt test. -/
theorem coded_halt_iff (cfg : ZConfig N) :
    cFstA A (ofNatA A (zConfigToNat cfg)) = zeroA A ↔ cfg.state = none := by
  rw [pa_ofNat_cFst pa]
  rcases cfg with ⟨_ | q, x, t⟩
  · simp only [zConfigToNat, cFstA, pa_cUnpair_cPair nat_models_PA, stateToNat, ofNat_zero_eq]
  · simp only [zConfigToNat, cFstA, pa_cUnpair_cPair nat_models_PA, stateToNat,
      pa_ofNat_succ_ne_zero pa, reduceCtorEq]

/-- A standard numeral bounds the actual execution, in both directions.
No standardness of the ambient model or of unrestricted histories is assumed. -/
theorem haltsWithin_iff (M : TM N) (b : Nat) :
    (A ⊨ haltsWithin M b) ↔ ∃ n ≤ b, (M.steps n Config.init).state = none := by
  rw [realize_haltsWithin pa]
  constructor
  · rintro ⟨k,a,c,small,z,run,done⟩
    obtain ⟨n,hn,rfl⟩ := pa_lt_ofNat_cases pa small
    have last := standard_prefix pa run n (pa_le_refl pa _)
    rw [run.2.2] at last
    rw [last, coded_halt_iff pa] at done
    refine ⟨n,by omega,?_⟩
    rw [← ZConfig.init_toConfig, ← TM.zsteps_toConfig]
    exact done
  · rintro ⟨n,hn,stop⟩
    rw [← ZConfig.init_toConfig, ← TM.zsteps_toConfig] at stop
    obtain ⟨a,c,run⟩ := zsteps_trace pa M n ZConfig.init
    have start : ofNatA A (zConfigToNat (ZConfig.init (N := N))) = initZConfigA A := by
      rw [zConfigToNat_init]
      simp only [initZConfigA, pa_ofNat_cPair pa, ← ofNat_zero_eq]
      rfl
    rw [start] at run
    exact ⟨_,a,c,(pa_ofNat_lt_iff pa).mpr (Nat.lt_succ_of_le hn),_,run,
      (coded_halt_iff pa _).mpr stop⟩

theorem native_halts_of_haltsWithin {M : TM N} {b : Nat} (h : A ⊨ haltsWithin M b) :
    ∃ n ≤ b, (M.steps n Config.init).state = none :=
  (haltsWithin_iff pa M b).mp h

end OpenTuring.Arithmetic.Model.BinaryHistory
