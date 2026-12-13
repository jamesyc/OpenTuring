/-
Copyright (c) 2026 James Chang

Use of this source code is governed by an MIT-style license that can be
found in the LICENSE file at the root of this repository.

SPDX-License-Identifier: MIT
-/
module
public import OpenTuring.Calculus.ProofCommands
public import OpenTuring.Encoding.Pairing.ModelDecode

/-! Encode a command and its continuation as a Cantor packet in an
arithmetic model. -/
@[expose] public section
namespace OpenTuring.Calculus.ProofCommands

open OpenTuring.Internal
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

noncomputable def packModelCommand (c : Command V) (tail : V) : V :=
  match c with
  | .mp p => cantor 0 (cantor p tail)
  | .drop p => cantor 1 (cantor p tail)
  | .nip p => cantor 2 (cantor p tail)
  | .extra p => cantor 3 (cantor p tail)
  | .ax k p y f => cantor (k + 4) (cantor p (cantor y (cantor f tail)))

theorem selector_cases (k : V) : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ ∃ m, k = m + 4 := by
  by_cases zero : k = 0
  · exact .inl zero
  obtain ⟨a, rfl⟩ := eq_succ_of_pos (pos_iff_ne_zero.mpr zero)
  by_cases za : a = 0
  · exact .inr (.inl (by simp [za]))
  obtain ⟨b, rfl⟩ := eq_succ_of_pos (pos_iff_ne_zero.mpr za)
  by_cases zb : b = 0
  · exact .inr (.inr (.inl (by subst b; norm_num)))
  obtain ⟨c, rfl⟩ := eq_succ_of_pos (pos_iff_ne_zero.mpr zb)
  by_cases zc : c = 0
  · exact .inr (.inr (.inr (.inl (by subst c; norm_num))))
  obtain ⟨m, rfl⟩ := eq_succ_of_pos (pos_iff_ne_zero.mpr zc)
  exact .inr (.inr (.inr (.inr ⟨m, by
    simp only [Arithmetic.add_assoc]
    rw [show (1 : V) + (1 + (1 + 1)) = 4 by norm_num]⟩)))

theorem packModelCommand_surjective (packet : V) : ∃ cmd tail, packModelCommand cmd tail = packet := by
  let selector := cantorLeft packet
  let fields := cantorRight packet
  let arg := cantorLeft fields
  let queue := cantorRight fields
  have head : cantor selector fields = packet := cantor_encode_decode packet
  have parts : cantor arg queue = fields := cantor_encode_decode fields
  have same : cantor selector (cantor arg queue) = packet := by rw [parts, head]
  rcases selector_cases selector with mp | drop | nip | extra | ⟨mode, large⟩
  · rw [mp] at same
    exact ⟨.mp arg, queue, same⟩
  · rw [drop] at same
    exact ⟨.drop arg, queue, same⟩
  · rw [nip] at same
    exact ⟨.nip arg, queue, same⟩
  · rw [extra] at same
    exact ⟨.extra arg, queue, same⟩
  · let y := cantorLeft queue
    let operands := cantorRight queue
    let form := cantorLeft operands
    let tail := cantorRight operands
    have parameters : cantor y operands = queue := cantor_encode_decode queue
    have final : cantor form tail = operands := cantor_encode_decode operands
    refine ⟨.ax mode arg y form, tail, ?_⟩
    change cantor (mode + 4) (cantor arg (cantor y (cantor form tail))) = packet
    rw [final, parameters, ← large, same]

end OpenTuring.Calculus.ProofCommands
