/-
Copyright (c) 2026 James Chang

Use of this source code is governed by an MIT-style license that can be
found in the LICENSE file at the root of this repository.

SPDX-License-Identifier: MIT
-/
module
public import OpenTuring.Encoding.Pairing.CantorBijection
public import Foundation.FirstOrder.Arithmetic.Induction.Basic
public import Mathlib.Tactic.NormNum

/-! The diagonal pairing used by the literal scheduler, with total
projections in every model of IΣ₁. The symbol codes use this pairing
independently of Foundation's internal tuple representation. -/
@[expose] public section
namespace OpenTuring.Internal

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

def cantorLeftDef : 𝚺ᴬ₁.Semisentence 2 :=
  .mkSigma “left code. ∃ right, !cantorDef code left right”

def cantorRightDef : 𝚺ᴬ₁.Semisentence 2 :=
  .mkSigma “right code. ∃ left, !cantorDef code left right”

section Models

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

theorem cantorPairWitness (n : V) : ∃ p : V × V, cantor p.1 p.2 = n := by
  obtain ⟨a, b, eq⟩ := cantor_surjective n
  exact ⟨(a, b), eq⟩

noncomputable def cantorDecode (n : V) : V × V :=
  Classical.choose (cantorPairWitness n)

theorem cantor_encode_decode (n : V) : cantor (cantorDecode n).1 (cantorDecode n).2 = n :=
  Classical.choose_spec (cantorPairWitness n)

theorem cantor_decode_iff (n a b : V) : cantorDecode n = (a, b) ↔ cantor a b = n := by
  constructor
  · intro eq
    have ran := cantor_encode_decode n
    rwa [eq] at ran
  · intro eq
    apply Prod.ext <;> first
    | exact (cantor_injective ((cantor_encode_decode n).trans eq.symm)).1
    | exact (cantor_injective ((cantor_encode_decode n).trans eq.symm)).2

noncomputable def cantorLeft (n : V) : V := (cantorDecode n).1
noncomputable def cantorRight (n : V) : V := (cantorDecode n).2

theorem cantorLeft_eval (a n : V) :
    cantorLeftDef.val.Evalb ![a,n] ↔ a = cantorLeft n := by
  rw [show cantorLeftDef.val.Evalb ![a,n] ↔ ∃ b, n = cantor a b from by
    simp [cantorLeftDef]]
  constructor
  · rintro ⟨b, proof⟩
    exact (congrArg Prod.fst ((cantor_decode_iff n a b).mpr proof.symm)).symm
  · intro proof
    exact ⟨cantorRight n, by rw [proof]; exact (cantor_encode_decode n).symm⟩

theorem cantorRight_eval (b n : V) :
    cantorRightDef.val.Evalb ![b,n] ↔ b = cantorRight n := by
  rw [show cantorRightDef.val.Evalb ![b,n] ↔ ∃ a, n = cantor a b from by
    simp [cantorRightDef]]
  constructor
  · rintro ⟨a, proof⟩
    exact (congrArg Prod.snd ((cantor_decode_iff n a b).mpr proof.symm)).symm
  · intro proof
    exact ⟨cantorLeft n, by rw [proof]; exact (cantor_encode_decode n).symm⟩

theorem cantorLeft_defined :
    𝚺ᴬ₁-Function₁[V] (cantorLeft : V → V) via cantorLeftDef := .mk fun v => by
  rw [Matrix.fun_eq_vec_two v]
  exact cantorLeft_eval _ _

theorem cantorRight_defined :
    𝚺ᴬ₁-Function₁[V] (cantorRight : V → V) via cantorRightDef := .mk fun v => by
  rw [Matrix.fun_eq_vec_two v]
  exact cantorRight_eval _ _

@[definability] instance cantorLeft_definable : 𝚺ᴬ₁-Function₁[V] (cantorLeft : V → V) :=
  cantorLeft_defined.to_definable

@[definability] instance cantorRight_definable : 𝚺ᴬ₁-Function₁[V] (cantorRight : V → V) :=
  cantorRight_defined.to_definable

@[simp] theorem cantorLeft_pair (a b : V) : cantorLeft (cantor a b) = a :=
  congrArg Prod.fst ((cantor_decode_iff (cantor a b) a b).mpr rfl)

@[simp] theorem cantorRight_pair (a b : V) : cantorRight (cantor a b) = b :=
  congrArg Prod.snd ((cantor_decode_iff (cantor a b) a b).mpr rfl)

theorem cantorDecode_nat (n : Nat) : cantorDecode n = OpenTuring.Encoding.Pairing.Cantor.unpair n := by
  let p := OpenTuring.Encoding.Pairing.Cantor.unpair n
  have code : cantor p.1 p.2 = n := by
    rw [cantor_nat]
    exact OpenTuring.Encoding.Pairing.Cantor.pair_unpair n
  exact (cantor_decode_iff n p.1 p.2).mpr code

theorem cantor_cast (a b : Nat) :
    ((OpenTuring.Encoding.Pairing.Cantor.pair a b : Nat) : V) = cantor (a : V) (b : V) := by
  apply (eq_cantor_iff _ _ _).mpr
  have h := cantor_eq a b
  rw [cantor_nat] at h
  exact_mod_cast h

theorem cantorLeft_cast (n : Nat) :
    cantorLeft (n : V) = ((OpenTuring.Encoding.Pairing.Cantor.unpair n).1 : V) := by
  rw [← cantorLeft_pair ((OpenTuring.Encoding.Pairing.Cantor.unpair n).1 : V)
    ((OpenTuring.Encoding.Pairing.Cantor.unpair n).2 : V), ← cantor_cast, OpenTuring.Encoding.Pairing.Cantor.pair_unpair]

theorem cantorRight_cast (n : Nat) :
    cantorRight (n : V) = ((OpenTuring.Encoding.Pairing.Cantor.unpair n).2 : V) := by
  rw [← cantorRight_pair ((OpenTuring.Encoding.Pairing.Cantor.unpair n).1 : V)
    ((OpenTuring.Encoding.Pairing.Cantor.unpair n).2 : V), ← cantor_cast, OpenTuring.Encoding.Pairing.Cantor.pair_unpair]

theorem cantorRight_le (n : V) : cantorRight n ≤ n := by
  rw [← cantor_encode_decode n]
  simp only [cantorRight_pair]
  rw [cantor_factor]
  simp

end Models

end OpenTuring.Internal
