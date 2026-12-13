/-
Copyright (c) 2026 James Chang

Use of this source code is governed by an MIT-style license that can be
found in the LICENSE file at the root of this repository.

SPDX-License-Identifier: MIT
-/
module
public import OpenTuring.Theory.I0.Witness
public import OpenTuring.SetTheory.Classes.RelativeConstructibleGraphs

/-! Semantic forms of the proper-ultrapower formulas in Foundation ZF. -/
@[expose] public section

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory.Graphs (atDef)

open OpenTuring.SetTheory.Classes (ConstructiblePoint class_zf)

namespace OpenTuring.Theory.I0

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Classes OpenTuring.SetTheory.Graphs

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

def Admissible (X a : V) : Prop := constructibleFunctionDef.Evalb ![X, a]
def CodeEqual (U a b : V) : Prop := ultrapowerEqDef.Evalb ![U, a, b]
def CodeMember (U a b : V) : Prop := ultrapowerMemDef.Evalb ![U, a, b]
def ValueAt (X U a y : V) : Prop := ultrapowerValueDef.Evalb ![X, U, a, y]

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
private theorem code_definable (U : V) (form : SetTheorySemisentence 3) :
    ℒₛₑₜ-relation[V] (fun a b => form.Evalb ![U, a, b]) := by
  let args : Fin 3 → SetTheorySemiterm V 2 := ![&U, #0, #1]
  refine ⟨(Rew.embSubsts args) ▹ form, fun e => ?_⟩
  rw [Semiformula.eval_embSubsts]
  have read : Semiterm.val e id ∘ args = ![U, e 0, e 1] := by
    simp [args, Matrix.comp_vecCons', Function.comp_def, Matrix.vec_single_eq_const]
  rw [read]

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
theorem equal_definable (U : V) : ℒₛₑₜ-relation[V] (CodeEqual U) :=
  code_definable U ultrapowerEqDef

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
theorem member_definable (U : V) : ℒₛₑₜ-relation[V] (CodeMember U) :=
  code_definable U ultrapowerMemDef

set_option maxRecDepth 2048 in
omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
theorem valueAt_definable (X U : V) : ℒₛₑₜ-relation[V] (ValueAt X U) := by
  let args : Fin 4 → SetTheorySemiterm V 2 := ![&X, &U, #0, #1]
  refine ⟨(Rew.embSubsts args) ▹ ultrapowerValueDef, fun e => ?_⟩
  change ((Rew.embSubsts args) ▹ ultrapowerValueDef).Eval e id ↔ ValueAt X U (e 0) (e 1)
  rw [Semiformula.eval_embSubsts]
  have read : Semiterm.val e id ∘ args = ![X, U, e 0, e 1] := by
    simp [args, Matrix.comp_vecCons', Matrix.vec_single_eq_const, Function.comp_def]
  simp only [read, ValueAt]

structure LocalCollapse (X U codes values graph : V) : Prop where
  transitive : IsTransitive values
  function : graph ∈ values ^ codes
  onto : range graph = values
  admissible : ∀ a ∈ codes, Admissible X a
  respects : ∀ a ∈ codes, ∀ b ∈ codes, ∀ x y,
    ⟨a, x⟩ₖ ∈ graph → ⟨b, y⟩ₖ ∈ graph → ((x = y ↔ CodeEqual U a b) ∧ (x ∈ y ↔ CodeMember U a b))
  closed : ∀ b ∈ codes, ∀ a, Admissible X a → CodeMember U a b → ∃ r ∈ codes, CodeEqual U a r

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
private theorem eval_two (form : SetTheorySemisentence 2) (x y : V) :
    form.Eval (x :> fun _ : Fin 1 => y) Empty.elim ↔ form.Evalb ![x, y] :=
  Iff.of_eq (congrArg (fun env => form.Eval env Empty.elim) (by rw [Matrix.vec_single_eq_const]))

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
theorem eval_three (form : SetTheorySemisentence 3) (x y z : V) :
    form.Eval (x :> y :> fun _ : Fin 1 => z) Empty.elim ↔ form.Evalb ![x, y, z] :=
  Iff.of_eq (congrArg (fun env => form.Eval env Empty.elim) (by rw [Matrix.vec_single_eq_const]))

theorem ultrapower_value_eval (X U a y : V) : ultrapowerValueDef.Evalb ![X, U, a, y] ↔
    ∃ codes values graph : V, a ∈ codes ∧ ⟨a, y⟩ₖ ∈ graph ∧ LocalCollapse X U codes values graph := by
  have readAt (g a y : V) : atDef.Eval (g :> a :> fun _ : Fin 1 => y) Empty.elim ↔ ⟨a, y⟩ₖ ∈ g :=
    (eval_three atDef g a y).trans (at_defines.iff ![g, a, y])
  have eligible (X a : V) : constructibleFunctionDef.Eval (X :> fun _ : Fin 1 => a) Empty.elim ↔ Admissible X a :=
    eval_two constructibleFunctionDef X a
  have equal (U a b : V) : ultrapowerEqDef.Eval (U :> a :> fun _ : Fin 1 => b) Empty.elim ↔ CodeEqual U a b :=
    eval_three ultrapowerEqDef U a b
  have member (U a b : V) : ultrapowerMemDef.Eval (U :> a :> fun _ : Fin 1 => b) Empty.elim ↔ CodeMember U a b :=
    eval_three ultrapowerMemDef U a b
  simp [ultrapowerValueDef, readAt, eligible, equal, member, IsTransitive.defined.iff, functionGraph_defines.iff,
    range.defined.iff, Matrix.comp_vecCons', Function.comp_def, Matrix.vec_single_eq_const]
  constructor
  · rintro ⟨r, inside, g, value, ordered, function, available, respects, closed⟩
    exact ⟨r, inside, range g, g, value, ordered, function, rfl, available, respects, closed⟩
  · rintro ⟨r, inside, v, g, value, ordered, function, rangeEq, available, respects, closed⟩
    subst v
    exact ⟨r, inside, g, value, ordered, function, available, respects, closed⟩

/-- The target's collapse predicate specifies total, surjective values
and compares them by the two pointwise ultrafilter relations. -/
theorem realizes_ultrapower_eval (X U : V) : realizesUltrapowerDef.Evalb ![X, U] ↔
    (∀ f, Admissible X f → ∃! y, RelativeConstructible X y ∧ ValueAt X U f y) ∧
    (∀ y, RelativeConstructible X y → ∃ f, Admissible X f ∧ ValueAt X U f y) ∧
    (∀ f g, Admissible X f → Admissible X g → ∀ y z,
      ValueAt X U f y → ValueAt X U g z →
      RelativeConstructible X y ∧ RelativeConstructible X z ∧
        ((y = z ↔ CodeEqual U f g) ∧ (y ∈ z ↔ CodeMember U f g))) := by
  have reads (X U a y : V) : ultrapowerValueDef.Eval (X :> U :> a :> fun _ : Fin 1 => y) Empty.elim ↔ ValueAt X U a y := by
    simp only [ValueAt, Matrix.vec_single_eq_const]
  have eligible (X a : V) : constructibleFunctionDef.Eval (X :> fun _ : Fin 1 => a) Empty.elim ↔ Admissible X a := by
    simp only [Admissible, Matrix.vec_single_eq_const]
  have equal (U a b : V) : ultrapowerEqDef.Eval (U :> a :> fun _ : Fin 1 => b) Empty.elim ↔ CodeEqual U a b := by
    simp only [CodeEqual, Matrix.vec_single_eq_const]
  have member (U a b : V) : ultrapowerMemDef.Eval (U :> a :> fun _ : Fin 1 => b) Empty.elim ↔ CodeMember U a b := by
    simp only [CodeMember, Matrix.vec_single_eq_const]
  simp [realizesUltrapowerDef, reads, eligible, equal, member, relativeConstructible_defines.iff,
    Matrix.comp_vecCons', Function.comp_def, Matrix.vec_single_eq_const]


theorem codeEqual_read (μ f g : V) : CodeEqual μ f g ↔
    ∃ A ∈ μ, ∀ t ∈ A, ∃ y, ⟨t,y⟩ₖ ∈ f ∧ ⟨t,y⟩ₖ ∈ g := by
  simp [CodeEqual, ultrapowerEqDef, at_defines.iff, Matrix.comp_vecCons', Function.comp_def, Matrix.vec_single_eq_const]

theorem codeMember_read (μ f g : V) : CodeMember μ f g ↔
    ∃ A ∈ μ, ∀ t ∈ A, ∃ x y, ⟨t,x⟩ₖ ∈ f ∧ ⟨t,y⟩ₖ ∈ g ∧ x ∈ y := by
  simp [CodeMember, ultrapowerMemDef, at_defines.iff, Matrix.comp_vecCons', Function.comp_def, Matrix.vec_single_eq_const]

/-- A representative is a constructible graph with the carrier as exact domain. -/
structure Representative (X : V) where
  graph : ConstructiblePoint X
  total : graph.val ∈ range graph.val ^ X

theorem representative_eval (X f : V) : Admissible X f ↔ ∃ r : Representative X, r.graph.val = f := by
  have reading : Admissible X f ↔
      RelativeConstructible X f ∧ f ∈ range f ^ X ∧ ∀ y ∈ range f, RelativeConstructible X y := by
    simp [Admissible, constructibleFunctionDef, relativeConstructible_defines.iff, functionGraph_defines.iff,
      range.defined.iff, Matrix.comp_vecCons', Function.comp_def, Matrix.vec_single_eq_const]
  rw [reading]
  constructor
  · rintro ⟨known, fn, _⟩
    exact ⟨⟨⟨f, known⟩, fn⟩, rfl⟩
  · rintro ⟨r, rfl⟩
    let := class_zf X
    refine ⟨r.graph.property, r.total, fun y hy => ?_⟩
    obtain ⟨x, entry⟩ := mem_range_iff.mp hy
    exact (class_pair_components r.graph entry).2

theorem Representative.admissible {X : V} (f : Representative X) : Admissible X f.graph.val :=
  (representative_eval X _).mpr ⟨f, rfl⟩

end OpenTuring.Theory.I0
