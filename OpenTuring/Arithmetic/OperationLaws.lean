/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under the Apache License, Version 2.0. See OpenTuring/NOTICE.md.
-/
module

/-! Arithmetic recursion laws over explicit operations, independently of syntax,
models, induction, or a first-order backend. -/

@[expose] public section

namespace OpenTuring.Arithmetic

/-- Successor injectivity and the addition/multiplication recursion equations.
The predecessor axiom and every induction principle are separate assumptions. -/
class OperationLaws {V : Type u} (zero : V) (succ : V → V)
    (add mul : V → V → V) : Prop where
  succ_ne_zero : ∀ x, succ x ≠ zero
  succ_inj : ∀ {x y}, succ x = succ y → x = y
  add_zero : ∀ x, add x zero = x
  add_succ : ∀ x y, add x (succ y) = succ (add x y)
  mul_zero : ∀ x, mul x zero = zero
  mul_succ : ∀ x y, mul x (succ y) = add (mul x y) x

end OpenTuring.Arithmetic
