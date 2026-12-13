module
public import OpenTuring.ClassicalProof.Arithmetic.Models
public import OpenTuring.Arithmetic.NativePA.Definability
public import OpenTuring.Encoding.Pairing.Model
public import Mathlib.Tactic.Ring

/-! The two PA carriers use opposite argument orders for Cantor pairing. -/
@[expose] public section
namespace OpenTuring.Arithmetic.NativePA.Pairing
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic
open OpenTuring.ClassicalProof.Arithmetic OpenTuring.ClassicalProof.Arithmetic.PAM
attribute [local instance] OpenTuring.Arithmetic.NativePA.arithmeticStructure

variable {V : Type}

def wrap (a : V) : PAM V := ⟨a⟩

@[simp] theorem wrap_raw (a : V) : (wrap a).raw = a := rfl

theorem wrap_inj {x y : V} : wrap x = wrap y ↔ x = y :=
  ⟨fun h => congrArg PAM.raw h, congrArg wrap⟩

variable [ORingStructure V]

@[simp] theorem raw_add (x y : PAM V) : (x+y).raw = x.raw+y.raw := rfl
@[simp] theorem raw_mul (x y : PAM V) : (x*y).raw = x.raw*y.raw := rfl
@[simp] theorem raw_zero : (0 : PAM V).raw = 0 := rfl
variable [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
local instance : PAModel V := OpenTuring.Arithmetic.NativePA.model

@[simp] theorem raw_one : (1 : PAM V).raw = 1 := by change (0 : V) + 1 = 1; rw [zero_add]
@[simp] theorem raw_nat (n : Nat) : (n : PAM V).raw = (n : V) := by
  induction n with
  | zero => simp only [Nat.cast_zero, raw_zero]
  | succ n ih => simp only [Nat.cast_succ, raw_add, raw_one, ih]
@[simp] theorem raw_two : (2 : PAM V).raw = (2 : V) := by
  simpa only [Nat.cast_ofNat] using raw_nat (V := V) 2
@[simp] theorem raw_three : (3 : PAM V).raw = (3 : V) := by
  simpa only [Nat.cast_ofNat] using raw_nat (V := V) 3
@[simp] theorem raw_four : (4 : PAM V).raw = (4 : V) := by
  simpa only [Nat.cast_ofNat] using raw_nat (V := V) 4

theorem wrap_le {a b : V} : wrap a ≤ wrap b ↔ a ≤ b := by
  change (∃ k : PAM V, wrap a + k = wrap b) ↔ a ≤ b
  constructor
  · rintro ⟨k, hk⟩
    have h := congrArg PAM.raw hk
    change a + k.raw = b at h
    exact h ▸ (by simp)
  · intro h
    obtain ⟨c, hc⟩ := exists_add_of_le h
    exact ⟨wrap c, PAM.ext hc.symm⟩

theorem wrap_lt {a b : V} : wrap a < wrap b ↔ a < b := by
  have h : wrap a + 1 = wrap (a+1) := by apply PAM.ext; simp only [raw_add, raw_one, wrap_raw]
  change wrap a + 1 ≤ wrap b ↔ a < b
  rw [h, wrap_le, Arithmetic.succ_le_iff_lt]

theorem raw_cantor (a b : V) :
    (mPair (wrap b) (wrap a)).raw = OpenTuring.Internal.cantor a b := by
  apply OpenTuring.Internal.cantor_eq_iff.mpr
  have h := congrArg PAM.raw (two_mul_mPair (wrap b) (wrap a))
  have e : 2 * (mPair (wrap b) (wrap a)).raw =
      2*b + (b+a) * (b+a+1) := by simpa only [raw_add, raw_mul, raw_two, raw_one, wrap_raw] using h
  rw [e]
  ring

end OpenTuring.Arithmetic.NativePA.Pairing
