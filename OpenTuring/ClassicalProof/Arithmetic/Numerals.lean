/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under the Apache License, Version 2.0. See OpenTuring/NOTICE.md.
-/
module
public import OpenTuring.ClassicalProof.Arithmetic.Models

/-! Cast inequalities for small numerals used as constructor tags. -/
@[expose] public section
namespace OpenTuring.ClassicalProof.Arithmetic.PAM
variable {M : Type*} [PAStructure M] [PAModel M]

theorem natCast_ne {a b : ℕ} (h : a ≠ b) : ((a : ℕ) : PAM M) ≠ ((b : ℕ) : PAM M) :=
  fun e ↦ h (natCast_inj_pam.mp e)

theorem pne01 : (0 : PAM M) ≠ 1 := by
  simpa only [Nat.cast_zero, Nat.cast_one] using natCast_ne (M := M) (by decide : 0 ≠ 1)
theorem pne02 : (0 : PAM M) ≠ 2 := by
  simpa only [Nat.cast_zero, Nat.cast_ofNat] using natCast_ne (M := M) (by decide : 0 ≠ 2)
theorem pne03 : (0 : PAM M) ≠ 3 := by
  simpa only [Nat.cast_zero, Nat.cast_ofNat] using natCast_ne (M := M) (by decide : 0 ≠ 3)
theorem pne04 : (0 : PAM M) ≠ 4 := by
  simpa only [Nat.cast_zero, Nat.cast_ofNat] using natCast_ne (M := M) (by decide : 0 ≠ 4)
theorem pne05 : (0 : PAM M) ≠ 5 := by
  simpa only [Nat.cast_zero, Nat.cast_ofNat] using natCast_ne (M := M) (by decide : 0 ≠ 5)
theorem pne12 : (1 : PAM M) ≠ 2 := by
  simpa only [Nat.cast_one, Nat.cast_ofNat] using natCast_ne (M := M) (by decide : 1 ≠ 2)
theorem pne13 : (1 : PAM M) ≠ 3 := by
  simpa only [Nat.cast_one, Nat.cast_ofNat] using natCast_ne (M := M) (by decide : 1 ≠ 3)
theorem pne14 : (1 : PAM M) ≠ 4 := by
  simpa only [Nat.cast_one, Nat.cast_ofNat] using natCast_ne (M := M) (by decide : 1 ≠ 4)
theorem pne15 : (1 : PAM M) ≠ 5 := by
  simpa only [Nat.cast_one, Nat.cast_ofNat] using natCast_ne (M := M) (by decide : 1 ≠ 5)
theorem pne23 : (2 : PAM M) ≠ 3 := by
  simpa only [Nat.cast_ofNat] using natCast_ne (M := M) (by decide : 2 ≠ 3)
theorem pne24 : (2 : PAM M) ≠ 4 := by
  simpa only [Nat.cast_ofNat] using natCast_ne (M := M) (by decide : 2 ≠ 4)
theorem pne25 : (2 : PAM M) ≠ 5 := by
  simpa only [Nat.cast_ofNat] using natCast_ne (M := M) (by decide : 2 ≠ 5)
theorem pne34 : (3 : PAM M) ≠ 4 := by
  simpa only [Nat.cast_ofNat] using natCast_ne (M := M) (by decide : 3 ≠ 4)
theorem pne35 : (3 : PAM M) ≠ 5 := by
  simpa only [Nat.cast_ofNat] using natCast_ne (M := M) (by decide : 3 ≠ 5)
theorem pne45 : (4 : PAM M) ≠ 5 := by
  simpa only [Nat.cast_ofNat] using natCast_ne (M := M) (by decide : 4 ≠ 5)

theorem pam_cast_0 : (0 : PAM M) = ((0 : ℕ) : PAM M) := by simp
theorem pam_cast_1 : (1 : PAM M) = ((1 : ℕ) : PAM M) := by simp
theorem pam_cast_2 : (2 : PAM M) = ((2 : ℕ) : PAM M) := by simp
theorem pam_cast_3 : (3 : PAM M) = ((3 : ℕ) : PAM M) := by simp
theorem pam_cast_4 : (4 : PAM M) = ((4 : ℕ) : PAM M) := by simp
theorem pam_cast_5 : (5 : PAM M) = ((5 : ℕ) : PAM M) := by simp

theorem pam_1_le_3 : (1 : PAM M) ≤ 3 := by
  rw [pam_cast_1, pam_cast_3, natCast_le_iff]; decide

theorem pam_2_le_3 : (2 : PAM M) ≤ 3 := by
  rw [pam_cast_2, pam_cast_3, natCast_le_iff]; decide

theorem pam_le3_ne4 {t : PAM M} (h : t ≤ 3) (h4 : t = 4) : False := by
  rw [h4, pam_cast_4, pam_cast_3, natCast_le_iff] at h; omega

theorem pam_le3_ne5 {t : PAM M} (h : t ≤ 3) (h5 : t = 5) : False := by
  rw [h5, pam_cast_5, pam_cast_3, natCast_le_iff] at h; omega

theorem tag_cases_six {t : PAM M} (ht : t < 6) :
    t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 := by
  have h5 : t ≤ 5 := lt_add_one_iff_le.mp (by simpa [show (6 : PAM M) = 5 + 1 by ring] using ht)
  rcases le_iff_lt_or_eq.mp h5 with hlt5 | rfl
  · have h4 : t ≤ 4 := lt_add_one_iff_le.mp (by simpa [show (5 : PAM M) = 4 + 1 by ring] using hlt5)
    rcases le_iff_lt_or_eq.mp h4 with hlt4 | rfl
    · have h3 : t ≤ 3 :=
        lt_add_one_iff_le.mp (by simpa [show (4 : PAM M) = 3 + 1 by ring] using hlt4)
      rcases le_iff_lt_or_eq.mp h3 with hlt3 | rfl
      · have h2 : t ≤ 2 :=
          lt_add_one_iff_le.mp (by simpa [show (3 : PAM M) = 2 + 1 by ring] using hlt3)
        rcases le_iff_lt_or_eq.mp h2 with hlt2 | rfl
        · have h1 : t ≤ 1 :=
            lt_add_one_iff_le.mp (by simpa [show (2 : PAM M) = 1 + 1 by ring] using hlt2)
          rcases le_iff_lt_or_eq.mp h1 with hlt1 | rfl
          · exact Or.inl (le_zero_iff_pam.mp (lt_add_one_iff_le.mp
              (by simpa only [zero_add] using hlt1)))
          · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))

end OpenTuring.ClassicalProof.Arithmetic.PAM
