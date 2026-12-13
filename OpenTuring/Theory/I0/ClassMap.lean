/-
Copyright (c) 2026 James Chang

Use of this source code is governed by an MIT-style license that can be
found in the LICENSE file at the root of this repository.

SPDX-License-Identifier: MIT
-/
module
public import OpenTuring.Theory.I0.OrdinalAction
public import OpenTuring.SetTheory.Classes.RelativeConstructibleModel
public import OpenTuring.SetTheory.Classes.CofinalElementarity
public import Foundation.FirstOrder.Tarski.HierarchicalDefinability.Absoluteness

/-! The elementary class map of the proper ultrapower witness. -/
@[expose] public section

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory

open OpenTuring.SetTheory.Classes (ConstructiblePoint RelativeStage includeStage class_zf)

namespace OpenTuring.Theory.I0

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped FFL.FirstOrder.Bounding
open OpenTuring.SetTheory.Classes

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

/-- Every point belongs to the image of a suitably large stage. -/
theorem Witness.classMap_cofinal {height κ lower X U graph : V} (w : Witness height κ lower X U graph)
    (y : ConstructiblePoint X) : ∃ x : ConstructiblePoint X, y.val ∈ (w.classMap x).val := by
  obtain ⟨a, ordinal, inStage⟩ := y.property
  obtain ⟨b, _, bOrdinal, mapsOrdinal, mapsStage, _, _⟩ := (stage_graphs X U).mp w.stages a ordinal
  let stage : ConstructiblePoint X := ⟨relativeConstructibleStage X a, stage_in_class X ordinal.toOrdinal⟩
  have covers : y.val ∈ relativeConstructibleStage X b :=
    stages_subset X (w.ordinal_le_image ordinal.toOrdinal bOrdinal.toOrdinal mapsOrdinal) y.val inStage
  exact ⟨stage, (w.classMap_value stage mapsStage).symm ▸ covers⟩

private theorem bounded_stage_eval {X : V} (α : Ordinal V) {n : Nat} {φ : SetTheorySemisentence n}
    (bounded : ℬ[∈, ℒₛₑₜ].Closure φ) (v : Fin n → RelativeStage X α) :
    φ.Evalb v ↔ φ.Evalb (includeStage X α ∘ v) := by
  let inclusion : RelativeStage X α ↪ₛ[ℒₛₑₜ] ConstructiblePoint X :=
    { toFun := includeStage X α
      func' := fun symbol _ => nomatch symbol
      rel' := by
        intro _ r args h
        cases r with
        | eq => exact congrArg (includeStage X α) h
        | mem => exact h
      rel_inv' := by
        intro _ r args h
        cases r with
        | eq =>
          change includeStage X α (args 0) = includeStage X α (args 1) at h
          exact Subtype.ext (congrArg (fun x : ConstructiblePoint X => x.val) h)
        | mem => exact h
      toFun_inj := fun _ _ h => Subtype.ext (congrArg (fun x : ConstructiblePoint X => x.val) h) }
  let : (ℬ[∈, ℒₛₑₜ]).IsInitial inclusion :=
    { operator_iff := by
        intro R h x y
        change R ∈ ({Semiformula.Operator.Mem.mem} : Set (Semiformula.Operator ℒₛₑₜ 2)) at h
        have same : R = Semiformula.Operator.Mem.mem := Set.mem_singleton_iff.mp h
        subst R
        simp only [Tarski.Structure.Mem.mem]; rfl
      initial := by
        intro R h x y inside
        change R ∈ ({Semiformula.Operator.Mem.mem} : Set (Semiformula.Operator ℒₛₑₜ 2)) at h
        have same : R = Semiformula.Operator.Mem.mem := Set.mem_singleton_iff.mp h
        subst R
        have found : y.val ∈ x.val := (Tarski.Structure.Mem.mem (L := ℒₛₑₜ) y (inclusion x)).mp inside
        exact ⟨⟨y.val, (stages_transitive X α).transitive _ x.property _ found⟩, Subtype.ext rfl⟩ }
  have agrees : inclusion ∘ v = includeStage X α ∘ v := rfl
  simpa only [Semiformula.Evalb.eq_1, Empty.eq_elim, agrees] using
    Bounding.bounded_absolute inclusion bounded v Empty.elim


/-- Transitivity makes bounded truth absolute at the two restriction stages. -/
theorem Witness.classMap_preserves_bounded {height κ lower X U graph : V} (w : Witness height κ lower X U graph)
    {n : Nat} {φ : SetTheorySemisentence n} (bounded : ℬ[∈, ℒₛₑₜ].Closure φ)
    (v : Fin n → ConstructiblePoint X) :
    φ.Evalb v ↔ φ.Evalb (w.classMap ∘ v) := by
  obtain ⟨a, parameters⟩ := containing_parameters v
  obtain ⟨b, g, ordinal, _, _, map, code⟩ := (stage_graphs X U).mp w.stages a a.ordinal
  let β := ordinal.toOrdinal
  have preserves : PreservesSatisfaction (relativeConstructibleStage X a.val)
    (relativeConstructibleStage X β.val) g :=
    (preservesSatisfaction_defines.iff ![relativeConstructibleStage X a.val,
      relativeConstructibleStage X β.val, g]).mp code
  let args (i : Fin n) : RelativeStage X a := ⟨(v i).val, parameters i⟩
  have edges (i : Fin n) : ⟨(v i).val, (w.classMap (v i)).val⟩ₖ ∈ g :=
    (map.map_iff (parameters i)).mp (w.classMap_at (v i))
  let images (i : Fin n) : RelativeStage X β :=
    ⟨(w.classMap (v i)).val, (mem_of_mem_functions map.1 (edges i)).2⟩
  have source : includeStage X a ∘ args = v := funext fun _ => Subtype.ext rfl
  have target : includeStage X β ∘ images = w.classMap ∘ v := funext fun _ => Subtype.ext rfl
  have law := (bounded_stage_eval a bounded args).symm.trans
    ((preserves.eval_iff φ args images edges).trans (bounded_stage_eval β bounded images))
  rwa [source, target] at law

/-- A cofinal bounded elementary map between models of ZF is elementary. -/
theorem Witness.classMap_elementary {height κ lower X U graph : V} (w : Witness height κ lower X U graph)
    {n : Nat} (φ : SetTheorySemisentence n) (v : Fin n → ConstructiblePoint X) :
    φ.Evalb v ↔ φ.Evalb (w.classMap ∘ v) := by
  let := class_zf X
  exact OpenTuring.SetTheory.CofinalElementarity.cofinal_elementary w.classMap
    w.classMap_cofinal (fun bounded => w.classMap_preserves_bounded bounded) φ v

/-- The elementary class map commutes with every first-order definable function. -/
theorem Witness.classMap_definable_function {height κ lower X U graph : V} (w : Witness height κ lower X U graph)
    {n : Nat} {f : (Fin n → ConstructiblePoint X) → ConstructiblePoint X}
    {φ : SetTheorySemisentence (n + 1)} (defines : DefinedFunction f φ) (args : Fin n → ConstructiblePoint X) :
    w.classMap (f args) = f (w.classMap ∘ args) := by
  have law := (w.classMap_elementary φ (f args :> args)).mp (defines.iff (f args :> args) |>.mpr rfl)
  rw [Matrix.comp_vecCons''] at law
  exact (defines.iff _).mp law

end OpenTuring.Theory.I0
