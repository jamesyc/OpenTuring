/-
Copyright (c) 2026 James Chang

Use of this source code is governed by an MIT-style license that can be
found in the LICENSE file at the root of this repository.

SPDX-License-Identifier: MIT
-/
module
public import OpenTuring.Theory.I0.Witness
public import OpenTuring.SetTheory.Classes.RelativeConstructibleFormulas

/-! The class map is determined by the witness, independently of either
the Foundation or the membership-fragment elementarity argument. -/
@[expose] public section

namespace OpenTuring.Theory.I0

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Classes (ConstructiblePoint)

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

attribute [local irreducible] MapAt

noncomputable def Witness.classMap {height κ lower X U graph : V} (w : Witness height κ lower X U graph)
    (x : ConstructiblePoint X) : ConstructiblePoint X :=
  let image := (w.class_image x.property).exists
  ⟨Classical.choose image, (Classical.choose_spec image).1⟩

theorem Witness.classMap_at {height κ lower X U graph : V} (w : Witness height κ lower X U graph)
    (x : ConstructiblePoint X) : MapAt X U x.val (w.classMap x).val :=
  (Classical.choose_spec (w.class_image x.property).exists).2

theorem Witness.classMap_value {height κ lower X U graph : V} (w : Witness height κ lower X U graph)
    (x : ConstructiblePoint X) {y : V} (maps : MapAt X U x.val y) : (w.classMap x).val = y := by
  obtain ⟨a, ordinal, inside⟩ := x.property
  obtain ⟨_, _, _, _, _, restriction, _⟩ := (stage_graphs X U).mp w.stages a ordinal
  exact (restriction.map_unique inside).unique (w.classMap_at x) maps

end OpenTuring.Theory.I0
