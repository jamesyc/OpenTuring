module
public import OpenTuring.Encoding.Pairing.Square
public import Foundation.FirstOrder.Arithmetic.IOpen.Basic

/-! Square pairing in arbitrary arithmetic models. All arguments, including
tags and bounds, range over the model. No external induction or standardness
of a code is used. -/
@[expose] public section
namespace OpenTuring.Encoding.Pairing.Square
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
variable {V : Type u} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

theorem lower_band (left right : V) : (left + right) * (left + right) ≤ pair left right := by
  simp [pair]

theorem upper_band (left right : V) : pair left right ≤ (left + right) * (left + right) + (left + right) := by
  simp [pair]

theorem band_gap (sum : V) : sum * sum + sum < (sum + 1) * (sum + 1) := by
  calc
    sum * sum + sum < sum * sum + sum + 1 := by simp
    _ ≤ sum * sum + sum + sum + 1 := by simp
    _ = (sum + 1) * (sum + 1) := by simp [add_mul,mul_add,add_assoc]

theorem left_le (left right : V) : left ≤ pair left right := by simp [pair]

theorem right_le (left right : V) : right ≤ pair left right := by
  calc
    right ≤ left + right := by simp
    _ ≤ (left + right) * (left + right) := by simp
    _ ≤ pair left right := lower_band left right

theorem diagonal_lt {left right otherLeft otherRight : V}
    (smaller : left + right < otherLeft + otherRight) : pair left right < pair otherLeft otherRight := by
  have step : left + right + 1 ≤ otherLeft + otherRight := succ_le_iff_lt.mpr smaller
  calc
    pair left right ≤ (left + right) * (left + right) + (left + right) := upper_band left right
    _ < (left + right + 1) * (left + right + 1) := band_gap _
    _ ≤ (otherLeft + otherRight) * (otherLeft + otherRight) :=
      mul_le_mul step step (Arithmetic.zero_le _) (Arithmetic.zero_le _)
    _ ≤ pair otherLeft otherRight := lower_band otherLeft otherRight

theorem pair_eq {left right otherLeft otherRight : V}
    (same : pair left right = pair otherLeft otherRight) : left = otherLeft ∧ right = otherRight := by
  have sums : left + right = otherLeft + otherRight := by
    rcases lt_trichotomy (left + right) (otherLeft + otherRight) with small | equal | large
    · exact False.elim ((ne_of_lt (diagonal_lt small)) same)
    · exact equal
    · exact False.elim ((ne_of_lt (diagonal_lt large)) same.symm)
  have leftSame : left = otherLeft := by
    have equation : (otherLeft + otherRight) * (otherLeft + otherRight) + left =
        (otherLeft + otherRight) * (otherLeft + otherRight) + otherLeft := by
      simpa only [pair,sums] using same
    exact add_left_cancel equation
  exact ⟨leftSame,add_left_cancel (by simpa only [leftSame] using sums)⟩

@[simp] theorem pair_inj {left right otherLeft otherRight : V} :
    pair left right = pair otherLeft otherRight ↔ left = otherLeft ∧ right = otherRight :=
  ⟨pair_eq,fun ⟨one,two⟩ => one ▸ two ▸ rfl⟩

@[simp] theorem pair_zero : pair (0 : V) 0 = 0 := by simp [pair]

@[simp] theorem pair_eq_zero {left right : V} : pair left right = 0 ↔ left = 0 ∧ right = 0 := by
  simpa only [pair_zero] using
    (pair_inj (left := left) (right := right) (otherLeft := 0) (otherRight := 0))

theorem binary_positive (tag left right : V) : 0 < binary tag left right := by simp [binary]

theorem tag_lt_binary (tag left right : V) : tag < binary tag left right :=
  lt_of_le_of_lt (left_le tag (pair left right)) (by simp [binary])

theorem left_lt_binary (tag left right : V) : left < binary tag left right :=
  lt_of_le_of_lt ((left_le left right).trans (right_le tag _)) (by simp [binary])

theorem right_lt_binary (tag left right : V) : right < binary tag left right :=
  lt_of_le_of_lt ((right_le left right).trans (right_le tag _)) (by simp [binary])

@[simp] theorem binary_inj {tag left right otherTag otherLeft otherRight : V} :
    binary tag left right = binary otherTag otherLeft otherRight ↔
      tag = otherTag ∧ left = otherLeft ∧ right = otherRight := by
  simp only [binary,add_left_inj,pair_inj]

@[simp] theorem binary_ne_zero (tag left right : V) : binary tag left right ≠ 0 :=
  ne_of_gt (binary_positive tag left right)

def pairDef : 𝚺ᴬ₀.Semisentence 3 := .mkSigma
  “out left right. out = (left + right) * (left + right) + left”

def binaryDef : 𝚺ᴬ₀.Semisentence 4 := .mkSigma
  “out tag left right. out =
    (tag + ((left + right) * (left + right) + left)) *
    (tag + ((left + right) * (left + right) + left)) + tag + 1”

instance pair_defined : 𝚺ᴬ₀-Function₂ (pair : V → V → V) via pairDef :=
  .mk fun v => by simp [pairDef,pair]
instance binary_defined : 𝚺ᴬ₀-Function₃ (binary : V → V → V → V) via binaryDef :=
  .mk fun v => by simp [binaryDef,binary,pair]

@[definability] instance pair_definable : 𝚺ᴬ₀-Function₂ (pair : V → V → V) :=
  pair_defined.to_definable
@[definability] instance binary_definable : 𝚺ᴬ₀-Function₃ (binary : V → V → V → V) :=
  binary_defined.to_definable
instance pair_definable' (Γ n) : Γᴬ_[n+1]-Function₂ (pair : V → V → V) := pair_definable.of_zero
instance binary_definable' (Γ n) : Γᴬ_[n+1]-Function₃ (binary : V → V → V → V) := binary_definable.of_zero

end OpenTuring.Encoding.Pairing.Square
