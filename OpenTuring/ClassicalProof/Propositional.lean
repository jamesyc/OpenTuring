module

/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under the Apache License, Version 2.0. See OpenTuring/NOTICE.md.
-/

/-! Boolean reflection shared by the derivation and proof-code calculi. -/
@[expose] public section

namespace OpenTuring.ClassicalProof

/-- Propositional skeletons. -/
inductive PF : Type where
  | atom (i : Nat) : PF
  | bot : PF
  | imp (a b : PF) : PF

namespace PF

def eval (v : Nat → Bool) : PF → Bool
  | atom i => v i
  | bot => false
  | imp a b => !(eval v a) || eval v b

def atomsLt (n : Nat) : PF → Bool
  | atom i => Nat.blt i n
  | bot => true
  | imp a b => atomsLt n a && atomsLt n b

def upd (v : Nat → Bool) (k : Nat) (b : Bool) : Nat → Bool := fun i => if i = k then b else v i

def check (p : PF) : Nat → (Nat → Bool) → Bool
  | 0, v => eval v p
  | k + 1, v => check p k (upd v k true) && check p k (upd v k false)

theorem eval_congr {v v' : Nat → Bool} (h : ∀ i, v i = v' i) : ∀ p : PF, eval v p = eval v' p
  | atom i => h i
  | bot => rfl
  | imp a b => by simp only [eval, eval_congr h a, eval_congr h b]

theorem check_spec (p : PF) : ∀ (k : Nat) (v : Nat → Bool), check p k v = true →
    ∀ v' : Nat → Bool, (∀ i, k ≤ i → v' i = v i) → eval v' p = true
  | 0, v, hc, v', hv => by
    have := eval_congr (fun i => hv i (Nat.zero_le i)) p
    rw [this]; exact hc
  | k + 1, v, hc, v', hv => by
    simp only [check, Bool.and_eq_true] at hc
    cases hk : v' k with
    | true =>
      refine check_spec p k _ hc.1 v' (fun i hi => ?_)
      simp only [upd]
      if hik : i = k then rw [ite_eq_left hik, hik, hk] else
        rw [ite_eq_right hik]; exact hv i (by omega)
    | false =>
      refine check_spec p k _ hc.2 v' (fun i hi => ?_)
      simp only [upd]
      if hik : i = k then rw [ite_eq_left hik, hik, hk] else
        rw [ite_eq_right hik]; exact hv i (by omega)

theorem atomsLt_imp {n : Nat} {a b : PF} (h : atomsLt n (imp a b) = true) :
    atomsLt n a = true ∧ atomsLt n b = true := by
  simp only [atomsLt, Bool.and_eq_true] at h; exact h

end PF
end OpenTuring.ClassicalProof
