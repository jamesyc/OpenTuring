/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under the Apache License, Version 2.0. See OpenTuring/NOTICE.md.
-/
module

public import OpenTuring.Calculus.CGB2.Codes
public import OpenTuring.ClassicalProof.Named.Hilbert
import OpenTuring.Calculus.SevenHead.Generic.RestrictedImplication

/-! A Cantor-coordinate involution between the native and named Hilbert code conventions,
preserving derivability. -/

open OpenTuring.Encoding.Pairing

@[expose] public section

namespace OpenTuring.ClassicalProof.CGB2Iso

open OpenTuring.ClassicalProof.Named

private theorem left_le_cI_calc (a b : Nat) : a ≤ OpenTuring.Calculus.CGB2.cI a b := by
  unfold OpenTuring.Calculus.CGB2.cI
  have := OpenTuring.Encoding.Pairing.Cantor.right_le b a; omega

private theorem right_le_cI_calc (a b : Nat) : b ≤ OpenTuring.Calculus.CGB2.cI a b := by
  unfold OpenTuring.Calculus.CGB2.cI
  have := OpenTuring.Encoding.Pairing.Cantor.left_le b a; omega

open OpenTuring.Calculus.SevenHead.RestrictedImplication

private def swappedImplicationRules :
    Rules OpenTuring.Calculus.CGB2.cI (· ≤ ·)
      (fun p => PLift (OpenTuring.Calculus.CGB2.CGB2Proof p)) where
  mp major minor := ⟨OpenTuring.Calculus.CGB2.CGB2Proof.mp major.down minor.down⟩
  row d h a u hle := ⟨OpenTuring.Calculus.CGB2.CGB2Proof.axA7 a d h u hle⟩
  refl := Nat.le_refl
  boundLeft b h := Nat.le_trans h (left_le_cI_calc _ b)
  boundRight a h := Nat.le_trans h (right_le_cI_calc a _)

/-! The two encodings need unrestricted A7 for transport: swapping
the Cantor coordinates need not preserve the order of formula codes. -/

theorem sw_axA7_any (a d h u : Nat) :
    OpenTuring.Calculus.CGB2.CGB2Proof (OpenTuring.Calculus.CGB2.cAxA7 a d h u) :=
  (rho8All swappedImplicationRules d h a u).down

theorem logic_axA7_any (a d h u : Nat) : CGB2Proof (cAxA7 a d h u) :=
  gb2_cAxA7_any a d h u

/-! ## 2. Self-Inverse Constructive Involution `sw : Nat → Nat` (`MUL4P4` `+4`-shifted) -/

def sw (n : Nat) : Nat :=
  if h : n < 4 then n
  else 4 * Cantor.pair (sw (Cantor.unpairRight ((n - 4) / 4))) (sw (Cantor.unpairLeft ((n - 4) / 4))) + 4 + (n - 4) % 4
termination_by n
decreasing_by
  · have hle : Cantor.unpairRight ((n - 4) / 4) ≤ (n - 4) / 4 := Cantor.unpair_right_le _
    omega
  · have hle : Cantor.unpairLeft ((n - 4) / 4) ≤ (n - 4) / 4 := Cantor.unpair_left_le _
    omega

theorem sw_lt4 {n : Nat} (h : n < 4) : sw n = n := by
  rw [sw, dite_eq_left h]

theorem sw_zero : sw 0 = 0 := sw_lt4 (by decide)
theorem sw_one : sw 1 = 1 := sw_lt4 (by decide)
theorem sw_two : sw 2 = 2 := sw_lt4 (by decide)

theorem sw_invol (n : Nat) : sw (sw n) = n := by
  rcases Nat.lt_or_ge n 4 with h | h
  · rw [sw_lt4 h, sw_lt4 h]
  · have hge : ¬ (n < 4) := by omega
    have hsw : sw n = 4 * Cantor.pair (sw (Cantor.unpairRight ((n - 4) / 4))) (sw (Cantor.unpairLeft ((n - 4) / 4))) + 4 +
      (n - 4) % 4 := by
      rw [sw, dite_eq_right hge]
    rw [hsw]
    let q := (n - 4) / 4
    let r := (n - 4) % 4
    have hr_lt : r < 4 := Nat.mod_lt (n - 4) (by decide)
    have hge4 : ¬ (4 * Cantor.pair (sw (Cantor.unpairRight q)) (sw (Cantor.unpairLeft q)) + 4 + r < 4) := by omega
    rw [sw, dite_eq_right hge4]
    have hdiv : (4 * Cantor.pair (sw (Cantor.unpairRight q)) (sw (Cantor.unpairLeft q)) + 4 + r - 4) / 4 =
        OpenTuring.Encoding.Pairing.Cantor.pair (sw (Cantor.unpairRight q)) (sw (Cantor.unpairLeft q)) := by
      omega
    have hmod : (4 * Cantor.pair (sw (Cantor.unpairRight q)) (sw (Cantor.unpairLeft q)) + 4 + r - 4) % 4 = r := by omega
    rw [hdiv, hmod, Cantor.unpairRight_pair, Cantor.unpairLeft_pair]
    have hlt1 : Cantor.unpairLeft q < n := by
      have bound : Cantor.unpairLeft q ≤ q := Cantor.unpair_left_le q
      omega
    have hlt2 : Cantor.unpairRight q < n := by
      have bound : Cantor.unpairRight q ≤ q := Cantor.unpair_right_le q
      omega
    rw [sw_invol (Cantor.unpairLeft q), sw_invol (Cantor.unpairRight q)]
    simp only [Cantor.unpairLeft, Cantor.unpairRight, Cantor.pair_unpair]
    omega
termination_by n

theorem sw_inj {a b : Nat} (h : sw a = sw b) : a = b := by
  have h1 := congrArg sw h
  rwa [sw_invol, sw_invol] at h1

private theorem sw_tag (x y t : Nat) (ht : t < 4) :
    sw (4 * Cantor.pair x y + 4 + t) = 4 * Cantor.pair (sw y) (sw x) + 4 + t := by
  have hge4 : ¬ (4 * Cantor.pair x y + 4 + t < 4) := by omega
  rw [sw, dite_eq_right hge4]
  have hdiv : (4 * Cantor.pair x y + 4 + t - 4) / 4 = OpenTuring.Encoding.Pairing.Cantor.pair x y := by
    omega
  have hmod : (4 * Cantor.pair x y + 4 + t - 4) % 4 = t := by omega
  rw [hdiv, hmod, Cantor.unpairRight_pair, Cantor.unpairLeft_pair]

theorem sw_cI_sw (a b : Nat) : sw (OpenTuring.Calculus.CGB2.cI a b) = cI (sw a) (sw b) :=
  by
  simpa [OpenTuring.Calculus.CGB2.cI, cI] using sw_tag b a 0 (by decide)

theorem sw_cQ_sw (x a : Nat) : sw (OpenTuring.Calculus.CGB2.cQ x a) = cQ (sw x) (sw a) :=
  by
  simpa [OpenTuring.Calculus.CGB2.cQ, cQ,
    Nat.add_assoc] using sw_tag x a 1 (by decide)

theorem sw_cM_sw (a b : Nat) : sw (OpenTuring.Calculus.CGB2.cM a b) = cM (sw a) (sw b) :=
  by
  simpa [OpenTuring.Calculus.CGB2.cM, cM,
    Nat.add_assoc] using sw_tag b a 2 (by decide)

theorem sw_cE_sw (a b : Nat) : sw (OpenTuring.Calculus.CGB2.cE a b) = cE (sw a) (sw b) :=
  by
  simpa [OpenTuring.Calculus.CGB2.cE, cE,
    Nat.add_assoc] using sw_tag b a 3 (by decide)

theorem sw_cI (a b : Nat) : sw (cI a b) = OpenTuring.Calculus.CGB2.cI (sw a) (sw b) := by
  simpa [cI, OpenTuring.Calculus.CGB2.cI] using sw_tag a b 0 (by decide)

theorem sw_cQ (x a : Nat) : sw (cQ x a) = OpenTuring.Calculus.CGB2.cQ (sw x) (sw a) := by
  simpa [cQ, OpenTuring.Calculus.CGB2.cQ,
    Nat.add_assoc] using sw_tag a x 1 (by decide)

theorem sw_cM (a b : Nat) : sw (cM a b) = OpenTuring.Calculus.CGB2.cM (sw a) (sw b) := by
  simpa [cM, OpenTuring.Calculus.CGB2.cM,
    Nat.add_assoc] using sw_tag a b 2 (by decide)

theorem sw_cE (a b : Nat) : sw (cE a b) = OpenTuring.Calculus.CGB2.cE (sw a) (sw b) := by
  simpa [cE, OpenTuring.Calculus.CGB2.cE,
    Nat.add_assoc] using sw_tag a b 3 (by decide)

theorem logic_of_sw {n : Nat} (hp : OpenTuring.Calculus.CGB2.CGB2Proof n) :
    CGB2Proof (sw n) := by
  induction hp with
  | ax0 => rw [sw_zero]; exact .ax0
  | axA16 a d h =>
    simp only [OpenTuring.Calculus.CGB2.cAxA16, sw_cI_sw, sw_cQ_sw, sw_two]
    exact .axA16 (sw a) (sw d) (sw h)
  | axA5' a d h =>
    simp only [OpenTuring.Calculus.CGB2.cAxA5', sw_cI_sw, sw_cQ_sw]
    exact .axA5' (sw a) (sw d) (sw h)
  | axA2 d h =>
    simp only [OpenTuring.Calculus.CGB2.cAxA2, sw_cI_sw, sw_cQ_sw, sw_cE_sw, sw_two]
    exact .axA2 (sw d) (sw h)
  | axA7 a d h u _ =>
    simp only [OpenTuring.Calculus.CGB2.cAxA7, sw_cI_sw]
    exact logic_axA7_any (sw a) (sw d) (sw h) (sw u)
  | axG a d h had hah =>
    simp only [OpenTuring.Calculus.CGB2.cAxG, OpenTuring.Calculus.CGB2.cVMQ,
      OpenTuring.Calculus.CGB2.cA34Q, OpenTuring.Calculus.CGB2.cCoreQ,
      OpenTuring.Calculus.CGB2.cHP, OpenTuring.Calculus.CGB2.cHS,
      OpenTuring.Calculus.CGB2.cSubQ, OpenTuring.Calculus.CGB2.cHB,
      sw_cI_sw, sw_cQ_sw, sw_cM_sw, sw_cE_sw, sw_two]
    exact .axG (sw a) (sw d) (sw h) (fun heq => had (sw_inj heq)) (fun heq => hah (sw_inj heq))
  | mp _ _ ih₁ ih₂ =>
    rw [sw_cI_sw] at ih₁
    exact .mp ih₁ ih₂
  | gen d _ ih =>
    rw [sw_cQ_sw]
    exact .gen (sw d) ih

theorem sw_of_logic {n : Nat} (hp : CGB2Proof n) :
    OpenTuring.Calculus.CGB2.CGB2Proof (sw n) := by
  induction hp with
  | ax0 => rw [sw_zero]; exact .ax0
  | axA16 a d h =>
    simp only [cAxA16, sw_cI, sw_cQ, sw_two]
    exact .axA16 (sw a) (sw d) (sw h)
  | axA5' a d h =>
    simp only [cAxA5', sw_cI, sw_cQ]
    exact .axA5' (sw a) (sw d) (sw h)
  | axA2 d h =>
    simp only [cAxA2, sw_cI, sw_cQ, sw_cE, sw_two]
    exact .axA2 (sw d) (sw h)
  | axA7 a d h u _ =>
    simp only [cAxA7, sw_cI]
    exact sw_axA7_any (sw a) (sw d) (sw h) (sw u)
  | axG a d h had hah =>
    simp only [cAxG, cVMQ, cA34Q, cCoreQ, cHP, cHS, cSubQ, cHB,
      sw_cI, sw_cQ, sw_cM, sw_cE, sw_two]
    exact .axG (sw a) (sw d) (sw h) (fun heq => had (sw_inj heq)) (fun heq => hah (sw_inj heq))
  | mp _ _ ih₁ ih₂ =>
    rw [sw_cI] at ih₁
    exact .mp ih₁ ih₂
  | gen d _ ih =>
    rw [sw_cQ]
    exact .gen (sw d) ih

theorem cGB2Inconsistent_iff :
    OpenTuring.Calculus.CGB2.CGB2Inconsistent ↔ Named.CGB2Inconsistent :=
  ⟨fun h => by have h1 := logic_of_sw h; rwa [sw_one] at h1,
   fun h => by have h1 := sw_of_logic h; rwa [sw_one] at h1⟩

end OpenTuring.ClassicalProof.CGB2Iso
