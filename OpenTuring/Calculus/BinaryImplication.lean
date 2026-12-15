module
public import OpenTuring.Calculus.Detachment
public import OpenTuring.Search.CounterExpressions

/-! A binary numeric language with even relation atoms and odd implications.

The first logical argument occupies the second Cantor coordinate, as in
`CounterExpressions.taggedNat`. The numeric guard in `Holds` rules
out implications whose consequent is a reserved code 0 or 1. These facts
concern this encoding, not any set-theoretic interpretation.
-/
@[expose] public section

namespace OpenTuring.Calculus.BinaryImplication

open OpenTuring.Search.CounterExpressions
open OpenTuring.Encoding.Pairing

def atom (a b : Nat) : Nat := taggedNat 2 0 a b
def imp (a b : Nat) : Nat := taggedNat 2 1 a b

@[simp] theorem atom_zero : atom 0 0 = 0 := rfl
@[simp] theorem atom_mod (a b : Nat) : atom a b % 2 = 0 := by
  simp [atom, taggedNat]
@[simp] theorem imp_mod (a b : Nat) : imp a b % 2 = 1 := by
  simp [imp, taggedNat]
@[simp] theorem atom_div (a b : Nat) : atom a b / 2 = Cantor.pair b a := by
  simp [atom, taggedNat]
@[simp] theorem imp_div (a b : Nat) : imp a b / 2 = Cantor.pair b a := by
  simp [imp, taggedNat, Nat.add_div]

theorem imp_eq {a b c d : Nat} (h : imp a b = imp c d) : a = c ∧ b = d := by
  have hp := congrArg (fun n => n / 2) h
  simp only [imp_div] at hp
  have hd := Cantor.pair_eq hp
  exact ⟨hd.2, hd.1⟩

theorem atom_ne_imp (a b c d : Nat) : atom a b ≠ imp c d := by
  intro h
  have hm := congrArg (fun n => n % 2) h
  simp only [atom_mod, imp_mod] at hm
  contradiction

theorem atom_left_le (a b : Nat) : a ≤ atom a b := by
  have h := Cantor.right_le b a
  simp only [atom, taggedNat, Nat.add_zero]
  omega

theorem atom_right_le (a b : Nat) : b ≤ atom a b := by
  have h := Cantor.left_le b a
  simp only [atom, taggedNat, Nat.add_zero]
  omega

theorem atom_ge_two_of_left_pos {a : Nat} (b : Nat) (ha : 0 < a) : 2 ≤ atom a b := by
  have h := Cantor.right_le b a
  simp only [atom, taggedNat, Nat.add_zero]
  omega

theorem atom_ge_two_of_right_pos (a : Nat) {b : Nat} (hb : 0 < b) : 2 ≤ atom a b := by
  have h := Cantor.left_le b a
  simp only [atom, taggedNat, Nat.add_zero]
  omega

theorem imp_left_lt (a b : Nat) : a < imp a b := by
  have h := Cantor.right_le b a
  simp only [imp, taggedNat]
  omega

theorem imp_right_lt (a b : Nat) : b < imp a b := by
  have h := Cantor.left_le b a
  simp only [imp, taggedNat]
  omega

theorem imp_pos (a b : Nat) : 0 < imp a b := by
  have h := imp_left_lt a b
  omega

/-- Relation semantics extended to all natural codes by implication.
The consequent guard is part of this numeric language. -/
def Holds (relation : Nat → Nat → Prop) (n : Nat) : Prop :=
  if n % 2 = 0 then
    relation (Cantor.unpair (n / 2)).2 (Cantor.unpair (n / 2)).1
  else
    1 < (Cantor.unpair (n / 2)).1 ∧
      (Holds relation (Cantor.unpair (n / 2)).2 → Holds relation (Cantor.unpair (n / 2)).1)
termination_by n
decreasing_by
  all_goals
    first
    | have h := Cantor.unpair_right_le (n / 2); omega
    | have h := Cantor.unpair_left_le (n / 2); omega

@[simp] theorem holds_atom (relation : Nat → Nat → Prop) (a b : Nat) :
    Holds relation (atom a b) ↔ relation a b := by
  rw [Holds]
  simp only [atom_mod, atom_div, Cantor.unpair_pair, ite_true]

@[simp] theorem holds_imp (relation : Nat → Nat → Prop) (a b : Nat) :
    Holds relation (imp a b) ↔ (1 < b ∧ (Holds relation a → Holds relation b)) := by
  rw [Holds]
  simp only [imp_mod, imp_div, Cantor.unpair_pair, show ¬(1 : Nat) = 0 from by decide,
    ite_false]

theorem holds_mp {relation : Nat → Nat → Prop} {a b : Nat}
    (h : Holds relation (imp a b)) (p : Holds relation a) : Holds relation b :=
  ((holds_imp relation a b).mp h).2 p

theorem not_holds_one (relation : Nat → Nat → Prop) : ¬Holds relation 1 := by
  change ¬Holds relation (imp 0 0)
  simp only [holds_imp]
  omega

theorem not_holds_three (relation : Nat → Nat → Prop) : ¬Holds relation 3 := by
  change ¬Holds relation (imp 0 1)
  simp only [holds_imp]
  omega

/-- Every implication in this grammar has a relation atom as antecedent. -/
inductive Shape : Nat → Prop where
  | atom (a b : Nat) : Shape (atom a b)
  | imp (a b : Nat) {c : Nat} : Shape c → Shape (imp (atom a b) c)

theorem Shape.imp_inv {a b : Nat} (h : Shape (BinaryImplication.imp a b)) : a % 2 = 0 ∧ Shape b := by
  generalize he : BinaryImplication.imp a b = n at h
  cases h with
  | atom x y => exact False.elim (atom_ne_imp x y a b he.symm)
  | imp x y hc =>
    have eq := imp_eq he
    exact ⟨by rw [eq.1, atom_mod], eq.2.symm ▸ hc⟩

end OpenTuring.Calculus.BinaryImplication
