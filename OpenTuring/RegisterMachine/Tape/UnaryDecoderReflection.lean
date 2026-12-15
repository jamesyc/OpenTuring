/-
Copyright (c) 2026 Google LLC. All rights reserved.
Adapted under the Apache License, Version 2.0. See OpenTuring/NOTICE.md.
-/
module
public import OpenTuring.Arithmetic.Model.BinaryHistory.Progress
public import OpenTuring.RegisterMachine.ModelReflection
public import OpenTuring.RegisterMachine.ModelSimulation
public import OpenTuring.RegisterMachine.Tape.UnaryDecoderArithmetic

@[expose] public section
namespace OpenTuring.RegisterMachine.UnaryDecoder

open OpenTuring.Encoding.Bits (bits bits_nil bits_cons bits_mod_two bits_div_two bits_append bits_replicate_true bits_lt_pow2)
open _root_.FirstOrder _root_.FirstOrder.Language
open OpenTuring.Machine.Binary.Terminal
open OpenTuring.RegisterMachine OpenTuring.Arithmetic.Model OpenTuring.Arithmetic.Model.BinaryHistory
open OpenTuring.RegisterMachine.ModelDefinability OpenTuring.RegisterMachine.ModelReachability
open OpenTuring.RegisterMachine.UnaryDecoder OpenTuring.RegisterMachine.UnaryDecoder.LeftShiftArithHW
open OpenTuring.Machine.Binary.Terminal.Window OpenTuring.RegisterMachine.UnaryFrame
open OpenTuring.RegisterMachine.ModelTransfer

/-! Positive progress for live unary register instructions and reflection of coded halting. -/

section PositiveStep

variable {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA)
include hPA

theorem twRun1_arithReachPos {N : ℕ} (M : TM N) (Lext Rext : A)
    (stop : Fin N → List Bool → Bool) (f : ℕ)
    {q q' : Fin N} {wl wl' : List Bool} {c c' : Bool} {rs rs' : List Bool}
    (hrun : twRun1 M stop f q wl (c :: rs) = some (q', wl', c' :: rs')) :
    ArithReachPos A M (winCfgA A q wl c rs Lext Rext) (winCfgA A q' wl' c' rs' Lext Rext) :=
  twRun1_arithFirstStep hPA M Lext Rext stop f hrun

theorem arith_rmStep_sound_pos {N R P : ℕ} (M : TM N) (hw : LeftShiftArithHW N R)
    (f : ℕ) (prog : Program (Fin R) (Fin P)) (sitePath : Fin P → List Bool) (live : Fin P → Bool)
    (ρ : List Bool)
    (hhw : hw.checkArithHW M = true)
    (hsites : ∀ pc : Fin P, hw.checkLiveSite M f prog sitePath live pc = true)
    {s s' : ArithRMState A R P} (hlive : live s.pc = true)
    (hn_halt : prog s.pc ≠ .halt) (hstep : ArithRMStep A prog s s') (n : A) :
    ∃ n' : A, live s'.pc = true ∧
      ArithReachPos A M (frameCodeA A hw sitePath ρ s n) (frameCodeA A hw sitePath ρ s' n') :=
  arith_rmStep_first hPA M hw f prog sitePath live ρ hhw hsites hlive hn_halt hstep n

end PositiveStep

section MainVMSoundness

variable {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA)
include hPA

theorem arithFrame_active {N R P : Nat} (hw : LeftShiftArithHW N R)
    (sitePath : Fin P → List Bool) (live : Fin P → Bool) (ρ : List Bool)
    {s : ArithRMState A R P} {z : A} (represented : ArithFrame hw sitePath live ρ s z) :
    cFstA A z ≠ zeroA A := by
  obtain ⟨_, n, rfl⟩ := represented
  unfold frameCodeA winCfgA
  simp only [cFstA, pa_cUnpair_cPair hPA]
  exact pa_ofNat_succ_ne_zero hPA hw.root.val

/-- The complete decoder provides a definable frame, strict progress between
live frames, and a physical terminal routine. -/
theorem arith_segmentSimulation {N R P : Nat} (M : TM N) (hw : LeftShiftArithHW N R)
    (f : Nat) (prog : Program (Fin R) (Fin P)) (sitePath : Fin P → List Bool)
    (live : Fin P → Bool) (ρ : List Bool)
    (hhw : hw.checkArithHW M = true)
    (hsites : ∀ pc : Fin P, hw.checkLiveSite M f prog sitePath live pc = true) :
    ModelSimulation.SegmentSimulation prog M (ArithFrame (A := A) hw sitePath live ρ) := by
  refine ⟨arithFrame_defined hPA hw sitePath live ρ, fun represented =>
    arithFrame_active hPA hw sitePath live ρ represented, ?_, ?_⟩
  · intro s t z represented running edge
    obtain ⟨active, n, rfl⟩ := represented
    obtain ⟨n', stays, reached⟩ :=
      arith_rmStep_sound_pos hPA M hw f prog sitePath live ρ hhw hsites active running edge n
    exact ⟨_, reached, stays, n', rfl⟩
  · intro s z represented stopped
    obtain ⟨active, n, rfl⟩ := represented
    exact arith_rmHalt_sound hPA M hw f prog sitePath live ρ hsites active stopped n

/-- Parametric backward contextual DAG VM soundness inside any `A ⊨ PA`:
if `M` halts from `frameCodeA A hw sitePath ρ s₀ n₀`, then `prog` halts from `s₀`. -/
theorem arith_rmHalts_of_haltsFrom {N R P : ℕ} (M : TM N) (hw : LeftShiftArithHW N R)
    (f : ℕ) (prog : Program (Fin R) (Fin P)) (sitePath : Fin P → List Bool) (live : Fin P → Bool)
    (ρ : List Bool)
    (hhw : hw.checkArithHW M = true)
    (hsites : ∀ pc : Fin P, hw.checkLiveSite M f prog sitePath live pc = true)
    (s₀ : ArithRMState A R P) (hstart : live s₀.pc = true) (n₀ : A)
    (hhalts : ArithHaltsFrom A M (frameCodeA A hw sitePath ρ s₀ n₀)) :
    ArithRMHalts A prog s₀ :=
  (arith_segmentSimulation hPA M hw f prog sitePath live ρ hhw hsites).register_halts_of_halts
    hPA ⟨hstart, n₀, rfl⟩ hhalts

end MainVMSoundness

end OpenTuring.RegisterMachine.UnaryDecoder
