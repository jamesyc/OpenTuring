module
public import OpenTuring.RegisterMachine.Tape.UnaryDecoderReflection

/-! Transport a native startup certificate to the internal simulation in a PA model. -/
@[expose] public section
namespace OpenTuring.RegisterMachine.UnaryDecoder.LeftShiftArithHW
open _root_.FirstOrder _root_.FirstOrder.Language OpenTuring.Machine.Binary.Terminal
open OpenTuring.Arithmetic.Model OpenTuring.Arithmetic.Model.BinaryHistory
open OpenTuring.Arithmetic.Model.BinaryHistory.ArithBoot OpenTuring.RegisterMachine.ModelTransfer

variable {N R P : Nat} [NeZero N] {A : Type} [L_arith.Structure A]
    (hw : LeftShiftArithHW N R) (pa : A ⊨ PA) {M : TM N}
    {path : Fin P → List Bool} {base : Int} {suffix : List Bool}
    (initial : State (Fin R) (Fin P)) {offset : Nat}
    (boot : M.Reaches Config.init
      (hw.frameZConfig path base suffix initial.pc initial.regs offset).toConfig)
include pa boot

theorem internal_boot :
    ArithReach A M (initZConfigA A)
      (frameCodeA A hw path suffix (ArithRMState.ofNat A initial) (ofNatA A offset)) := by
  have start : initZConfigA A = ofNatA A (zConfigToNat (ZConfig.init (N := N))) := by
    rw [zConfigToNat_init]
    simp only [initZConfigA, ← pa_ofNat_cPair pa]
    rfl
  rw [start, ← frameCodeA_ofNat pa hw path base suffix initial offset]
  exact reaches_arithReachA pa (by rw [ZConfig.init_toConfig]; exact boot)

/-- Only startup has standard length. Both halting witnesses can have
nonstandard length, and both live in the same model. -/
theorem internal_halts_iff_register {prog : Program (Fin R) (Fin P)} {fuel : Nat}
    {live : Fin P → Bool} (hardware : hw.checkArithHW M = true)
    (sites : ∀ p, (hw.decoderChecks M fuel path).checkLiveSite prog live p = true)
    (active : live initial.pc = true) :
    (A ⊨ sigma1Halts M) ↔ ArithRMHalts A prog (ArithRMState.ofNat A initial) := by
  have startup := hw.internal_boot pa initial boot
  rw [realize_sigma1Halts pa]
  constructor
  · rintro ⟨k, a, b, z, run, halt⟩
    apply arith_rmHalts_of_haltsFrom pa M hw fuel prog path live suffix
      hardware sites _ active (ofNatA A offset)
    apply arithHaltsFrom_of_reach_bwd pa startup _ ⟨z, ⟨k, a, b, run⟩, halt⟩
    simp only [frameCodeA, winCfgA, cFstA, pa_cUnpair_cPair pa]
    exact pa_ofNat_succ_ne_zero pa hw.root.val
  · intro run
    have sim := arith_haltsFrom_of_rmHalts pa M hw fuel prog path live suffix
      hardware sites _ active (ofNatA A offset) run
    obtain ⟨z, ⟨k, a, b, hist⟩, halt⟩ := arithHaltsFrom_of_reach pa startup sim
    exact ⟨k, a, b, z, hist, halt⟩

end OpenTuring.RegisterMachine.UnaryDecoder.LeftShiftArithHW
