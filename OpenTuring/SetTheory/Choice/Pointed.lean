/-
Copyright (c) 2026 James Chang

Use of this source code is governed by an MIT-style license that can be
found in the LICENSE file at the root of this repository.

SPDX-License-Identifier: MIT
-/
module
public import Foundation.FirstOrder.SetTheory.FunctionSet

/-! Pointed dependent choice over the model's internal natural numbers. -/
@[expose] public section

namespace OpenTuring.SetTheory.Choice

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

/-- A branch starts at the designated point and follows the given serial relation. -/
def PointedRelation {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭] (r X : V) : Prop :=
  ∀ a : V, r ⊆ X ×ˢ X → a ∈ X →
    (∀ x ∈ X, ∃ y ∈ X, ⟨x, y⟩ₖ ∈ r) →
    ∃ c ∈ X ^ (ω : V), ⟨0, a⟩ₖ ∈ c ∧
      ∀ n ∈ (ω : V), ∀ x y, ⟨n, x⟩ₖ ∈ c → ⟨SetTheory.succ n, y⟩ₖ ∈ c → ⟨x, y⟩ₖ ∈ r

/-- Pointed dependent choice restricted to relations on one carrier. -/
def PointedOn {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭] (X : V) : Prop :=
  ∀ r, PointedRelation r X

/-- Pointed dependent choice over the model's own sets and natural numbers. -/
def PointedDC (V : Type*) [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭] : Prop :=
  ∀ r X : V, PointedRelation r X

end OpenTuring.SetTheory.Choice
