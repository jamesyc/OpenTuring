/-
Copyright (c) 2026 James Chang

Use of this source code is governed by an MIT-style license that can be
found in the LICENSE file at the root of this repository.

SPDX-License-Identifier: MIT
-/
module
public import OpenTuring.Theory.I0.UltrapowerEvents

/-! The collapsed identity evaluates image graphs in the given witness. -/
@[expose] public section

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory.Classes (ConstructiblePoint basePoint)

namespace OpenTuring.Theory.I0

open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Classes OpenTuring.SetTheory.Recursion

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {height κ lower X U graph : V} [(ConstructiblePoint X)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

local notation "Point" => ConstructiblePoint X

private theorem value_definable (g : Point) : ℒₛₑₜ-function₁ (value g) :=
  DefinableFunction₂.comp (F := value) (DefinableFunction.const g) (DefinableFunction.projection 0)

omit [Point↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
theorem Witness.representative_value_exists (w : Witness height κ lower X U graph) (f : Representative X) :
    ∃! y, RelativeConstructible X y ∧ ValueAt X U f.graph.val y :=
  ((realizes_ultrapower_eval X U).mp w.collapse).1 _ f.admissible

/-- Evaluate a representative using the transitive collapse from the
actual I₀ witness. -/
noncomputable def Witness.ultrapowerValue (w : Witness height κ lower X U graph) (f : Representative X) : Point :=
  let found := (w.representative_value_exists f).exists
  ⟨Classical.choose found, (Classical.choose_spec found).1⟩

omit [Point↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
theorem Witness.ultrapowerValue_at (w : Witness height κ lower X U graph) (f : Representative X) :
    ValueAt X U f.graph.val (w.ultrapowerValue f).val :=
  (Classical.choose_spec (w.representative_value_exists f).exists).2

omit [Point↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
theorem Witness.ultrapowerValue_onto (w : Witness height κ lower X U graph) :
    Function.Surjective w.ultrapowerValue := by
  intro z
  obtain ⟨f, admissible, value⟩ := ((realizes_ultrapower_eval X U).mp w.collapse).2.1 z.val z.property
  obtain ⟨r, rfl⟩ := (representative_eval X f).mp admissible
  exact ⟨r, Subtype.ext ((w.representative_value_exists r).unique
    ⟨(w.ultrapowerValue r).property, w.ultrapowerValue_at r⟩ ⟨z.property, value⟩)⟩

theorem Witness.ultrapowerValues_compare (w : Witness height κ lower X U graph) (f g : Representative X) :
    (w.ultrapowerValue f = w.ultrapowerValue g ↔ Large U (fun t => value f.graph t = value g.graph t)) ∧
    (w.ultrapowerValue f ∈ w.ultrapowerValue g ↔ Large U (fun t => value f.graph t ∈ value g.graph t)) := by
  have filter := (constructibleUltrafilter_eval X U).mp w.ultrafilter
  have same := (((realizes_ultrapower_eval X U).mp w.collapse).2.2 _ _ f.admissible g.admissible
    _ _ (w.ultrapowerValue_at f) (w.ultrapowerValue_at g)).2.2
  exact ⟨Subtype.ext_iff.trans (same.1.trans (representative_equal filter f g)),
    same.2.trans (representative_member filter f g)⟩

private theorem Witness.ultrapowerValue_constant (w : Witness height κ lower X U graph) (x : Point) :
    w.ultrapowerValue (Representative.constant x) = w.classMap x := by
  have atX := (embedding_at_eval U x (w.classMap x).val).mp (w.classMap_at x)
  exact Subtype.ext ((w.representative_value_exists (Representative.constant x)).unique
    ⟨(w.ultrapowerValue (Representative.constant x)).property, w.ultrapowerValue_at _⟩
    ⟨(w.classMap x).property, atX⟩)

private noncomputable def doubletonRepresentative (f g : Representative X) : Representative X :=
  Representative.ofDefinable (fun t => doubleton (value f.graph t) (value g.graph t))
    (Language.DefinableFunction₂.comp (F := doubleton) (value_definable f.graph) (value_definable g.graph))

private theorem doubletonRepresentative_value (f g : Representative X) (t : Point) (inside : t.val ∈ X) :
    value (doubletonRepresentative f g).graph t = doubleton (value f.graph t) (value g.graph t) :=
  Representative.ofDefinable_value _ _ t inside

private theorem Witness.ultrapowerValue_doubleton (w : Witness height κ lower X U graph) (f g : Representative X) :
    w.ultrapowerValue (doubletonRepresentative f g) = doubleton (w.ultrapowerValue f) (w.ultrapowerValue g) := by
  have filter := (constructibleUltrafilter_eval X U).mp w.ultrafilter
  apply mem_ext_iff.mpr
  intro z
  obtain ⟨r, rfl⟩ := w.ultrapowerValue_onto z
  rw [(w.ultrapowerValues_compare r (doubletonRepresentative f g)).2, mem_doubleton_iff,
    (w.ultrapowerValues_compare r f).1, (w.ultrapowerValues_compare r g).1]
  have leftDef : ℒₛₑₜ-predicate (fun t => value r.graph t = value f.graph t) :=
    Language.DefinableRel.comp (P := Eq) (value_definable r.graph) (value_definable f.graph)
  refine Iff.trans ?_ (large_or filter leftDef)
  apply large_congr_on_carrier filter
  intro t ht
  rw [doubletonRepresentative_value f g t ht, mem_doubleton_iff]

private noncomputable def pairRepresentative (f g : Representative X) : Representative X :=
  doubletonRepresentative (doubletonRepresentative f f) (doubletonRepresentative f g)

private theorem kpair_as_doubletons (x y : Point) :
    (⟨x, y⟩ₖ : Point) = doubleton (doubleton x x) (doubleton x y) := by
  change ({{x}, {x, y}} : Point) = _
  rw [pair_eq_doubleton ({x} : Point) ({x, y} : Point), pair_eq_doubleton x y, singleton_def]

private theorem pairRepresentative_value (f g : Representative X) (t : Point) (within : t.val ∈ X) :
    value (pairRepresentative f g).graph t = (⟨value f.graph t, value g.graph t⟩ₖ : Point) := by
  simp only [pairRepresentative, doubletonRepresentative_value, within, kpair_as_doubletons]

private theorem Witness.ultrapowerValue_pair (w : Witness height κ lower X U graph) (f g : Representative X) :
    w.ultrapowerValue (pairRepresentative f g) = (⟨w.ultrapowerValue f, w.ultrapowerValue g⟩ₖ : Point) := by
  simp only [pairRepresentative, w.ultrapowerValue_doubleton, kpair_as_doubletons]

private noncomputable def identityRepresentative : Representative X :=
  Representative.ofDefinable (fun x => x) (by definability)

private theorem identityRepresentative_value (t : Point) (inside : t.val ∈ X) :
    value (identityRepresentative (X := X)).graph t = t :=
  Representative.ofDefinable_value _ _ t inside

/-- The collapsed identity is in the fixed carrier, and evaluating
the image of a graph there gives its collapsed representative value. -/
theorem Witness.ultrapower_evaluation_point (w : Witness height κ lower X U graph) :
    ∃ seed : Point, seed ∈ basePoint X ∧
      ∀ f : Representative X, ⟨seed, w.ultrapowerValue f⟩ₖ ∈ w.classMap f.graph := by
  have filter := (constructibleUltrafilter_eval X U).mp w.ultrafilter
  let C := basePoint X
  let index := identityRepresentative (X := X)
  have fixed : w.classMap C = C := Subtype.ext (w.classMap_value C w.fixesCarrier)
  refine ⟨w.ultrapowerValue index, ?_, fun f => ?_⟩
  · have inside : Large U (fun t => value index.graph t ∈ value (Representative.constant C).graph t) := by
      refine ⟨C, filter.carrier, fun t ht => ?_⟩
      change value index.graph t ∈ value (Representative.constant C).graph t
      have atIndex : value index.graph t = t := identityRepresentative_value t ht
      rw [atIndex, Representative.constant_value _ _ ht]
      exact ht
    have read := (w.ultrapowerValues_compare index (Representative.constant C)).2.mpr inside
    rwa [w.ultrapowerValue_constant, fixed] at read
  · have edge : Large U (fun t => value (pairRepresentative index f).graph t ∈ value (Representative.constant f.graph).graph t) := by
      refine ⟨C, filter.carrier, fun t ht => ?_⟩
      change value (pairRepresentative index f).graph t ∈ value (Representative.constant f.graph).graph t
      have atIndex : value index.graph t = t := identityRepresentative_value t ht
      rw [pairRepresentative_value _ _ t ht, atIndex, Representative.constant_value _ _ ht]
      exact f.value_entry t ht
    have read := (w.ultrapowerValues_compare (pairRepresentative index f) (Representative.constant f.graph)).2.mpr edge
    rw [w.ultrapowerValue_pair, w.ultrapowerValue_constant] at read
    exact read

end OpenTuring.Theory.I0
