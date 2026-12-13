/-
The well-founded decoder proof follows the Apache-2.0 decoder pattern in
the upstream Cryptids proof (Copyright (c) 2026 Google LLC). See the repository's
provenance notes for the exact source module.
The coordinate order here is the exact order in OpenTuring.Calculus.CGB2.Codes,
not the older Cryptids numerical encoding.
-/
module
public import OpenTuring.Calculus.CGB2.Primitive
open OpenTuring.Encoding.Pairing

@[expose] public section

namespace OpenTuring.Calculus.CGB2.Semantics
open OpenTuring.Calculus.CGB2
open Primitive

/-- The two falsum atoms and the two truth atoms of the native calculus. -/
def atom : Nat → Formula
  | 1 | 2 => .F
  | _ => .I .F .F

/-- Total decoding of the actual OpenTuring-library code convention.  It is
separate from any assertion that the decoded axioms have a model. -/
def decode (n : Nat) : Formula :=
  if _small : n < 4 then atom n
  else
    let p := Cantor.unpair ((n - 4) / 4)
    match (n - 4) % 4 with
    | 0 => .I (decode p.2) (decode p.1)
    | 1 => .Q p.1 (decode p.2)
    | 2 => .N p.1 p.2
    | _ => .E p.1 p.2
termination_by n
decreasing_by
  all_goals
    have left := OpenTuring.Encoding.Pairing.Cantor.unpair_left_le ((n - 4) / 4)
    have right := OpenTuring.Encoding.Pairing.Cantor.unpair_right_le ((n - 4) / 4)
    omega

theorem decode_small {n : Nat} (small : n < 4) : decode n = atom n := by
  rw [decode, dite_eq_left small]

theorem decode_zero : decode 0 = .I .F .F := by
  rw [decode_small (by decide)]; rfl

theorem decode_one : decode 1 = .F := by
  rw [decode_small (by decide)]; rfl

theorem decode_falsum : decode cF = .F := by
  rw [decode_small (by decide)]; rfl

private theorem implication_coordinates (a b : Nat) :
    (cI a b - 4) / 4 = Cantor.pair b a ∧ (cI a b - 4) % 4 = 0 := by
  unfold cI; constructor <;> omega

private theorem quantifier_coordinates (x a : Nat) :
    (cQ x a - 4) / 4 = Cantor.pair x a ∧ (cQ x a - 4) % 4 = 1 := by
  unfold cQ; constructor <;> omega

private theorem membership_coordinates (a b : Nat) :
    (cM a b - 4) / 4 = Cantor.pair b a ∧ (cM a b - 4) % 4 = 2 := by
  unfold cM; constructor <;> omega

private theorem inequality_coordinates (a b : Nat) :
    (cE a b - 4) / 4 = Cantor.pair b a ∧ (cE a b - 4) % 4 = 3 := by
  unfold cE; constructor <;> omega

theorem decode_implication (a b : Nat) : decode (cI a b) = .I (decode a) (decode b) := by
  rw [decode, dite_eq_right (show ¬cI a b < 4 by unfold cI; omega)]
  simp only [(implication_coordinates a b).1, (implication_coordinates a b).2,
    OpenTuring.Encoding.Pairing.Cantor.unpair_pair]

theorem decode_quantifier (x a : Nat) : decode (cQ x a) = .Q x (decode a) := by
  rw [decode, dite_eq_right (show ¬cQ x a < 4 by unfold cQ; omega)]
  simp only [(quantifier_coordinates x a).1, (quantifier_coordinates x a).2,
    OpenTuring.Encoding.Pairing.Cantor.unpair_pair]

theorem decode_membership (a b : Nat) : decode (cM a b) = .N b a := by
  rw [decode, dite_eq_right (show ¬cM a b < 4 by unfold cM; omega)]
  simp only [(membership_coordinates a b).1, (membership_coordinates a b).2,
    OpenTuring.Encoding.Pairing.Cantor.unpair_pair]

theorem decode_inequality (a b : Nat) : decode (cE a b) = .E b a := by
  rw [decode, dite_eq_right (show ¬cE a b < 4 by unfold cE; omega)]
  simp only [(inequality_coordinates a b).1, (inequality_coordinates a b).2,
    OpenTuring.Encoding.Pairing.Cantor.unpair_pair]

/-- Every emitted primitive formula is recovered exactly, including its
binder labels and the orientation of its two atomic coordinates. -/
theorem decode_code (p : Formula) : decode p.code = p := by
  induction p with
  | F => exact decode_falsum
  | I p q hp hq => simp only [Formula.code, decode_implication, hp, hq]
  | Q x p hp => simp only [Formula.code, decode_quantifier, hp]
  | N x y => exact decode_membership y x
  | E x y => exact decode_inequality y x

/-- Ordinary membership semantics for a decoded numerical formula. Native
`E(a,b)` is interpreted as inequality, following the C_NEQ interpretation. -/
def Holds {V : Type u} (mem : V → V → Prop) (s : Nat → V) (n : Nat) : Prop :=
  (decode n).eval mem (fun x y => x ≠ y) s

theorem holds_falsum {V : Type u} (mem : V → V → Prop) (s : Nat → V) :
    Holds mem s cF ↔ False := by
  rw [Holds, decode_falsum]; rfl

theorem holds_zero {V : Type u} (mem : V → V → Prop) (s : Nat → V) : Holds mem s 0 := by
  rw [Holds, decode_zero]
  exact fun h => h

theorem not_holds_one {V : Type u} (mem : V → V → Prop) (s : Nat → V) : ¬ Holds mem s 1 := by
  rw [Holds, decode_one]
  exact fun h => h

theorem holds_implication {V : Type u} (mem : V → V → Prop) (s : Nat → V) (a b : Nat) :
    Holds mem s (cI a b) ↔ (Holds mem s a → Holds mem s b) := by
  rw [Holds, decode_implication]; rfl

theorem holds_quantifier {V : Type u} (mem : V → V → Prop) (s : Nat → V) (x a : Nat) :
    Holds mem s (cQ x a) ↔ ∀ v, Holds mem (OpenTuring.Store.set s x v) a := by
  rw [Holds, decode_quantifier]; rfl

theorem holds_membership {V : Type u} (mem : V → V → Prop) (s : Nat → V) (a b : Nat) :
    Holds mem s (cM a b) ↔ ¬mem (s b) (s a) := by
  rw [Holds, decode_membership]; rfl

theorem holds_inequality {V : Type u} (mem : V → V → Prop) (s : Nat → V) (a b : Nat) :
    Holds mem s (cE a b) ↔ s a ≠ s b := by
  rw [Holds, decode_inequality]
  exact ne_comm

/-- This is a syntactic-semantic binding for the literal source AST, not a
model-existence or proof-completeness theorem. -/
theorem holds_code {V : Type u} (mem : V → V → Prop) (s : Nat → V) (p : Formula) :
    Holds mem s p.code ↔ p.eval mem (fun x y => x ≠ y) s := by
  rw [Holds, decode_code]

end OpenTuring.Calculus.CGB2.Semantics
