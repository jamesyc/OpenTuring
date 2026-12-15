/-
Copyright (c) 2026 James Chang

Use of this source code is governed by an MIT-style license that can be
found in the LICENSE file at the root of this repository.

SPDX-License-Identifier: MIT
-/
module
public import OpenTuring.Theory.I0.UltrapowerData
public import OpenTuring.Theory.I0.Witness
public import OpenTuring.SetTheory.Classes.RelativeConstructibleGraphs

/-! Semantic forms of the proper-ultrapower formulas in Foundation ZF. -/
@[expose] public section

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory.Graphs (atDef)

namespace OpenTuring.Theory.I0

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Classes OpenTuring.SetTheory.Graphs

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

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

theorem codeEqual_read (μ f g : V) : CodeEqual μ f g ↔
    ∃ A ∈ μ, ∀ t ∈ A, ∃ y, ⟨t,y⟩ₖ ∈ f ∧ ⟨t,y⟩ₖ ∈ g := by
  simp [CodeEqual, ultrapowerEqDef, at_defines.iff, Matrix.comp_vecCons', Function.comp_def, Matrix.vec_single_eq_const]

theorem codeMember_read (μ f g : V) : CodeMember μ f g ↔
    ∃ A ∈ μ, ∀ t ∈ A, ∃ x y, ⟨t,x⟩ₖ ∈ f ∧ ⟨t,y⟩ₖ ∈ g ∧ x ∈ y := by
  simp [CodeMember, ultrapowerMemDef, at_defines.iff, Matrix.comp_vecCons', Function.comp_def, Matrix.vec_single_eq_const]

end OpenTuring.Theory.I0
