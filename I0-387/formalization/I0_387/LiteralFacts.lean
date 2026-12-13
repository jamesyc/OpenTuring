module
public import I0_387.Machine

public section
namespace I0_387
open OpenTuring.Machine.Offset

private theorem workingRows : ∀ q : Fin 387, ∀ b : Bool,
    row offsetMachine q b ≠ 0 ∧ (row offsetMachine q b - 1) / 4 ≤ 387 ∧
    ((row offsetMachine q b - 1) / 4 = 387 ↔ q.val = 123 ∧ b = false) := by
  decide +kernel

set_option exponentiation.threshold 1000 in
/-- The packed table has exactly 387 working states. Its sole transition to
the halt label is the zero arm of state 123. The table code includes the
terminal write and move. -/
theorem exactTable (q : Nat) (b : Bool) :
    (row offsetMachine q b ≠ 0 ↔ q < 387) ∧ (row offsetMachine q b - 1) / 4 ≤ 387 ∧
    ((row offsetMachine q b - 1) / 4 = 387 ↔ q = 123 ∧ b = false) := by
  by_cases h : q < 387
  · have facts := workingRows ⟨q,h⟩ b
    exact ⟨⟨fun _ => h, fun _ => facts.1⟩, facts.2⟩
  · have upper : machine < 2048^774 := by decide +kernel
    have width : 774 ≤ 2*q + b.toNat := by omega
    have zero : row offsetMachine q b = 0 := by
      change machine / 2048 ^ (2*q + b.toNat) % 2048 = 0
      rw [Nat.div_eq_of_lt (Nat.lt_of_lt_of_le upper (Nat.pow_le_pow_right (by decide) width))]
    simp [zero,h]
    omega

end I0_387
