module
public import OpenTuring.RegisterMachine.ModelArithmetic
@[expose] public section

/-! Definability follows the register interface, independently of the number
of registers, source variables, and the program that uses them. -/

namespace OpenTuring.Arithmetic.RegisterDefinability
open OpenTuring.FirstOrder
open _root_.FirstOrder _root_.FirstOrder.Language OpenTuring.Arithmetic.Model

variable {A : Type*} [L_arith.Structure A]

/-- Pack a coordinatewise definable finite register family of any source arity. -/
theorem pack (hPA : A ⊨ PA) {arity n : Nat} {regs : (Fin arity → A) → Fin n → A}
    (defined : ∀ i, FiniteDefinableFunction L_arith A (fun xs => regs xs i)) :
    FiniteDefinableFunction L_arith A (fun xs => packFinA A (regs xs)) := by
  induction n with
  | zero => exact .const (zeroA A)
  | succ n ih =>
    exact (pa_definableFun2_cPair hPA).app₂ (defined 0)
      (ih (regs := fun xs i => regs xs i.succ) (fun i => defined i.succ))

/-- Updating one fixed register preserves coordinatewise definability at every arity. -/
theorem update {arity : Nat} {Reg : Type*} [DecidableEq Reg]
    {regs : (Fin arity → A) → Reg → A} {value : (Fin arity → A) → A} (r : Reg)
    (defined : ∀ i, FiniteDefinableFunction L_arith A (fun xs => regs xs i))
    (value_defined : FiniteDefinableFunction L_arith A value) :
    ∀ i, FiniteDefinableFunction L_arith A
      (fun xs => OpenTuring.Store.set (regs xs) r (value xs) i) := by
  intro i
  by_cases h : i = r
  · simpa only [OpenTuring.Store.set, ite_eq_left h] using value_defined
  · simpa only [OpenTuring.Store.set, ite_eq_right h] using defined i

end OpenTuring.Arithmetic.RegisterDefinability
