module
public import OpenTuring.SetTheory.Classes.Coded.BoundedPreimage
public import OpenTuring.Theory.I0.Iteration.Ultrapower.UltrapowerRepresentatives
public import Foundation.FirstOrder.SetTheory.Ordinal
public import Foundation.FirstOrder.SetTheory.Z.Z
public import OpenTuring.SetTheory.Rank.FoundationCollection
public import OpenTuring.SetTheory.Coding.FoundationOperations
public import OpenTuring.SetTheory.Classes.RelativeConstructibleFormulas
public import OpenTuring.SetTheory.Rank.CodedLevels
public import OpenTuring.SetTheory.Classes.FiniteConstructibleSubsets

public section

open OpenTuring.SetTheory.Classes (base_in_class class_mem)

open OpenTuring.SetTheory.Coding.FormulaWords

open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Classes (ConstructiblePoint)

namespace OpenTuring.Theory.I0.Iteration

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Coding.AssignmentCode (At)
open OpenTuring.SetTheory.Coding.SetAssignments (at_iff_mem_kpair at_defines)
open OpenTuring.SetTheory.Graphs (atDef)
open OpenTuring.SetTheory.Graphs (functionGraph functionGraph_defines)
open OpenTuring.SetTheory.Rank (cumulativeLevel)
open OpenTuring.SetTheory.RelativeHierarchy

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

@[expose] noncomputable def rankLowerPoint (γ : Ordinal V) : ConstructiblePoint (cumulativeLevel (γ.succ : V)) :=
  ⟨cumulativeLevel (γ : V), class_mem (base_in_class _) ((OpenTuring.SetTheory.Rank.level_succ γ).symm ▸ self_mem_power _)⟩

variable {X : V} [(ConstructiblePoint X)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

local notation "Point" => ConstructiblePoint X

theorem preimage_definable (W b : Point) : ℒₛₑₜ-function₁ (fun t => boundedPreimage W t b) := by
  definability

/-- The canonical representative of a carrier element pulls it back
along the graph supplied as the input. -/
noncomputable def preimageRepresentative (W b : Point) : Representative X :=
  Representative.ofDefinable (fun t => boundedPreimage W t b) (preimage_definable W b)

theorem preimageRepresentative_point (W b t : Point) (inside : t.val ∈ X) :
    (preimageRepresentative W b).value t = boundedPreimage W t b :=
  Representative.ofDefinable_value _ _ t inside

theorem preimageRepresentative_value (W b t : Point) (ht : t.val ∈ X) :
    ((preimageRepresentative W b).value t).val = boundedPreimage W.val t.val b.val := by
  rw [preimageRepresentative_point W b t ht, class_preimage_val]

@[expose] def IsPreimageGraph (X W b f : V) : Prop :=
  f ∈ range f ^ X ∧ ∀ t ∈ X, (⟨t, boundedPreimage W t b⟩ₖ : V) ∈ f

def preimageGraphDef : SetTheorySemisentence 4 :=
  “C W b f. ∃ Y, !range.dfn Y f ∧ !OpenTuring.SetTheory.Graphs.functionGraph f Y C ∧ ∀ t ∈ C, ∃ y,
    (∀ x, x ∈ y ↔ x ∈ W ∧ ∃ u ∈ b, !atDef t x u) ∧ !atDef f t y”

theorem preimageGraph_defines : ℒₛₑₜ-relation₄[V] IsPreimageGraph via preimageGraphDef := by
  refine .mk fun v => ?_
  let E := fun (x y : V) => x ∈ y
  have read (f t W b : V) : (∃ y : V, (∀ x : V, x ∈ y ↔ x ∈ W ∧ ∃ u ∈ b, At E t x u) ∧ At E f t y) ↔
      (⟨t, boundedPreimage W t b⟩ₖ : V) ∈ f := by
    rw [← at_iff_mem_kpair]
    constructor
    · rintro ⟨y, members, edge⟩
      have same : y = boundedPreimage W t b := mem_ext_iff.mpr fun x => (members x).trans mem_boundedPreimage_at.symm
      exact same ▸ edge
    · exact fun edge => ⟨_, fun _ => mem_boundedPreimage_at, edge⟩
  simp [preimageGraphDef, IsPreimageGraph, at_defines.iff, OpenTuring.SetTheory.Graphs.functionGraph_defines.iff, range.defined.iff,
    Matrix.comp_vecCons', Function.comp_def, Matrix.vec_single_eq_const, E, read]

theorem isPreimageGraph_definable (X W : V) : ℒₛₑₜ-relation[V] (IsPreimageGraph X W) := by
  letI := (preimageGraph_defines (V := V)).to_definable
  exact Language.DefinableRel₄.comp (P := IsPreimageGraph) (Language.DefinableFunction.const X)
    (Language.DefinableFunction.const W) (Language.DefinableFunction.projection 0)
    (Language.DefinableFunction.projection 1)

theorem preimageGraph_spec (W b : Point) {f : V} :
    IsPreimageGraph X W.val b.val f ↔ f = (preimageRepresentative W b).graph.val := by
  let actual := preimageRepresentative W b
  have edge (t : V) (ht : t ∈ X) : (⟨t, boundedPreimage W.val t b.val⟩ₖ : V) ∈ actual.graph.val := by
    let p : Point := ⟨t, class_mem (base_in_class X) ht⟩
    have atP := (at_iff_mem_kpair _ _ _).mp ((actual.value_at p (actual.value p) ht).mp rfl)
    exact (preimageRepresentative_value W b p ht) ▸ atP
  constructor
  · rintro ⟨fn, values⟩
    have included (u v : V) (uFn : u ∈ range u ^ X)
        (left : ∀ t ∈ X, (⟨t, boundedPreimage W.val t b.val⟩ₖ : V) ∈ u)
        (right : ∀ t ∈ X, (⟨t, boundedPreimage W.val t b.val⟩ₖ : V) ∈ v) : u ⊆ v := by
      intro p hp
      obtain ⟨t, ht, x, _, rfl⟩ := mem_prod_iff.mp (subset_prod_of_mem_function uFn p hp)
      letI : IsFunction u := IsFunction.of_mem uFn
      exact (IsFunction.unique hp (left t ht)).symm ▸ right t ht
    exact subset_antisymm (included f _ fn values edge) (included _ f actual.total edge values)
  · rintro rfl
    exact ⟨actual.total, edge⟩

end OpenTuring.Theory.I0.Iteration
