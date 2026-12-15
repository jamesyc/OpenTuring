module

public import OpenTuring.RegisterMachine.Tape.UnaryLocalArithmetic

/-! The native unary cap frame agrees with its PA-model code under numerals.
This supplies a reusable boundary between a finite native startup and an
unbounded internal register simulation.
-/

@[expose] public section
namespace OpenTuring.RegisterMachine.UnaryDecoder.LocalArithmetic

open _root_.FirstOrder _root_.FirstOrder.Language
open OpenTuring.Arithmetic.Model OpenTuring.Arithmetic.Model.BinaryHistory
open OpenTuring.Machine.Binary.Terminal
open OpenTuring.RegisterMachine.UnaryFrame
open OpenTuring.Encoding.Bits

variable {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA)
include hPA

theorem capCode_ofNat {N : Nat} (state : Fin N) (head : Int)
    (registers : List Nat) (padding : Nat) (right : List Bool) :
    ofNatA A (zConfigToNat (⟨some state, head,
      ⟨List.replicate padding true ++ [false, false] ++ registerBits registers [], true, right⟩⟩ : ZConfig N)) =
      capCode state (registers.map (ofNatA A)) (ofNatA A padding) (ofNatA A (bits right)) := by
  simp only [zConfigToNat, stateToNat, capCode, cfgRC, ← pa_ofNat_cPair hPA]
  congr 2
  · rw [← ofNat_zero_eq (A := A), ← bits_nil, fileCodeA_ofNat hPA, pa_ofNat_mul hPA,
      show 4 * bits (registerBits registers []) =
        bits ([false, false] ++ registerBits registers []) from by
        rw [bits_append]; simp [bits_cons],
      onesCodeA_ofNat hPA, listCodeA_ofNat hPA, ← bits_append]
    simp only [List.append_assoc]
  · have modulus := pa_mod_two_mul_add hPA (b := true) (ofNatA A (bits right))
    have quotient := pa_div_two_mul_add hPA (b := true) (ofNatA A (bits right))
    simp only [ite_true] at modulus quotient ⊢
    rw [modulus, quotient]

end OpenTuring.RegisterMachine.UnaryDecoder.LocalArithmetic
