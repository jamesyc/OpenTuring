module
public import OpenTuring.Calculus.SevenHead.Internal.CGB2Recode
public import OpenTuring.Calculus.SevenHead.Internal.Tait.Sequent
public import OpenTuring.Arithmetic.FunctionNumerals
@[expose] public section

namespace OpenTuring.Internal
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

theorem CGB2Recode.recode_natCast (n : Nat) :
    recode (n : V) = (recode n : Nat) := by
  simpa only [Matrix.cons_val_zero,Matrix.head_cons] using
    OpenTuring.ArithmeticModel.function_numerals (V := V) graph
      (fun v => recode (v 0)) (fun v => recode (v 0))
      recode_defined recode_defined ![n]

theorem Tait.chiS_natCast (m p : Nat) :
    chiS (m : V) (p : V) = (chiS m p : Nat) := by
  simpa only [Matrix.cons_val_zero,Matrix.cons_val_one] using
    OpenTuring.ArithmeticModel.function_numerals (V := V) chiSDef
      (fun v => chiS (v 0) (v 1)) (fun v => chiS (v 0) (v 1))
      Disj.chiS_defined Disj.chiS_defined ![m,p]

/-- The complete internal set-formula compiler is absolute on the numeral
of a standard closed sentence. -/
theorem Tait.recode_chiS_quote (p : Sentence ℒₛₑₜ) :
    CGB2Recode.recode (chiS (0 : V) (⌜p⌝ : V)) =
      (CGB2Recode.recode (chiS (0 : Nat) (⌜p⌝ : Nat)) : Nat) := by
  rw [← Sentence.coe_quote_eq_quote]
  rw [show (0 : V) = ((0 : Nat) : V) by simp,chiS_natCast,CGB2Recode.recode_natCast]

end OpenTuring.Internal
