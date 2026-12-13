/-
Copyright (c) 2026 James Chang
Copyright 2026 Google LLC

Use of this source code is governed by an MIT-style
license that can be found in the LICENSE file or at
https://opensource.org/licenses/MIT.

SPDX-License-Identifier: MIT

-/
module

public import Std

@[expose] public section

namespace OpenTuring.RegisterMachine.UnaryFrame

/-- Left-going unary register file: `registerBits (v :: vs) X = 1^{v+1} ++ 0 :: registerBits vs X`. -/
def registerBits : List Nat → List Bool → List Bool
  | [], X => X
  | v :: vs, X => List.replicate (v + 1) true ++ false :: registerBits vs X

theorem registerBits_append (a b : List Nat) (X : List Bool) :
    registerBits (a ++ b) X = registerBits a (registerBits b X) := by
  induction a with
  | nil => rfl
  | cons v vs ih => simp [registerBits, ih]

theorem registerBits_cons (v : Nat) (vs : List Nat) (X : List Bool) :
    registerBits (v :: vs) X = List.replicate (v + 1) true ++ false :: registerBits vs X := rfl

theorem registerBits_eq_append (vs : List Nat) (X : List Bool) :
    registerBits vs X = registerBits vs [] ++ X := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp [registerBits, ih]

/-- Inductive characterization of `00`-free lists not ending in `false` (the exact class of
right-of-hole tape segments crossed by the 7-state leftward-shifting arithmetic core!). -/
inductive SafeRight : List Bool → Prop where
  | nil : SafeRight []
  | cons_true {xs} : SafeRight xs → SafeRight (true :: xs)
  | cons_false_true {xs} : SafeRight xs → SafeRight (false :: true :: xs)

theorem SafeRight.prepend_replicate_true {xs : List Bool} (m : Nat) (h : SafeRight xs) :
    SafeRight (List.replicate m true ++ xs) := by
  induction m with
  | zero => exact h
  | succ m ih =>
    rw [List.replicate_succ, List.cons_append]
    exact .cons_true ih

theorem SafeRight.registerBits_reverse (vs : List Nat) : SafeRight (registerBits vs []).reverse := by
  induction vs with
  | nil => exact .nil
  | cons v vs ih =>
    have h1 : registerBits (v :: vs) [] = (List.replicate (v + 1) true ++ [false]) ++ registerBits vs [] := by
      simp [registerBits, List.append_assoc]
    rw [h1, List.reverse_append, List.reverse_append, List.reverse_replicate]
    -- Need `SafeRight ((registerBits vs []).reverse ++ (false :: List.replicate (v + 1) true))`
    have h_app : ∀ {a b : List Bool}, SafeRight a → SafeRight b → SafeRight (a ++ b) := by
      intro a b ha hb
      induction ha with
      | nil => exact hb
      | cons_true _ iha => exact .cons_true iha
      | cons_false_true _ iha => exact .cons_false_true iha
    refine h_app ih ?_
    rw [List.reverse_singleton, List.singleton_append, List.replicate_succ]
    simpa using SafeRight.cons_false_true (.prepend_replicate_true v .nil)

end OpenTuring.RegisterMachine.UnaryFrame
