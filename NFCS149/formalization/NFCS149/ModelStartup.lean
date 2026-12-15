module

public import NFCS149.NativeStartup
public import NFCS149.InstalledStartup
public import OpenTuring.RegisterMachine.ModelMacros.Native

/-! The proved native startup segments persist in every PA model.
The initial constants are standard numerals, including the symbolic cold
stack. Subsequent halting witnesses may have nonstandard lengths.
-/

@[expose] public section
namespace NFCS149.ModelStartup

open _root_.FirstOrder _root_.FirstOrder.Language
open OpenTuring OpenTuring.Arithmetic.Model OpenTuring.RegisterMachine
open OpenTuring.RegisterMachine.ModelMacros
open NFCS149.RegisterProgram NFCS149.RegisterMacros
open OpenTuring.Encoding.Pairing

variable {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA)
include hPA

/-- The seven-register native prefix, retaining the explicit virtual W value. -/
theorem cold_to_first_word :
    Continuation beforeWordProgram
      (ArithRMState.ofNat A ⟨coldEntry, bank 0 0 9 0 30 0 49 1⟩)
      (ArithRMState.ofNat A ⟨label 8, bank 0 0 0 0 NativeStartup.cacheAtFirstWord 0
        (Cantor.pack ColdStack.beforeBorrow 49) 1⟩) :=
  Continuation.of_native hPA NativeStartup.cold_to_first_word_ghost_one

/-- After actual installation, the symbolic borrowed stack reaches the first
ordinary refill epoch in every PA model. -/
theorem installed_to_epoch (cache : Nat) :
    Continuation program
      (ArithRMState.ofNat A ⟨label 9,
        bank 0 0 0 0 cache 0 (Cantor.pack ColdStack.beforeBorrow 49 - 1) 0⟩)
      (ArithRMState.ofNat A ⟨label 8, bank 0 0 0 0 0 0 (Cantor.pair 3 0) 2⟩) :=
  Continuation.of_native hPA (InstalledStartup.installed_to_epoch cache)

end NFCS149.ModelStartup
