module
public import OpenTuring.Theory.I0.Iteration.Ultrapower.ClassMap
public import Foundation.FirstOrder.Tarski.HierarchicalDefinability.Absoluteness
public import OpenTuring.SetTheory.Classes.CofinalElementarity
public import OpenTuring.SetTheory.Classes.Coded.MapOperations
public import OpenTuring.Theory.I0.Iteration.Rank.PowerRestriction

public section

open OpenTuring.SetTheory.Classes (relativeConstructibleStage stage_in_class stages_subset stages_transitive)

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Classes (ConstructiblePoint basePoint RelativeStage includeStage class_zf containing_parameters)

namespace OpenTuring.Theory.I0.Iteration

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Coding.AssignmentCode (At)
open OpenTuring.SetTheory.Coding.SetElementarity (domainMem)
open OpenTuring.FirstOrder.MembershipFragment (Elementary)
open OpenTuring.FirstOrder.MembershipFragment (lower lower_eval toFormula toFormula_eval)
open OpenTuring.SetTheory.RelativeHierarchy

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

local notation "E" => (fun (a b : V) => a ∈ b)

attribute [local instance] stageSetStructure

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
  letI : (ℬ[∈, ℒₛₑₜ]).IsInitial inclusion :=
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

theorem bounded_stage_truth {X : V} (α : Ordinal V) {n : Nat} {φ : SetTheorySemisentence n}
    (bounded : ℬ[∈, ℒₛₑₜ].Closure φ) (v : Fin n → RelativeStage X α) :
    (lower φ id Empty.elim).eval (domainMem (relativeConstructibleStage X α)) v ↔
      φ.Evalb (includeStage X α ∘ v) := by
  have semantics : (lower φ id Empty.elim).eval (domainMem (relativeConstructibleStage X α)) v ↔
      φ.Evalb v := by
    have membership : (fun x y : RelativeStage X α => x ∈ y) =
        domainMem (relativeConstructibleStage X α) := rfl
    simpa only [Semiformula.Evalb.eq_1, Function.comp_id, Empty.eq_elim, membership] using
      lower_eval (V := RelativeStage X α) φ id Empty.elim v
  exact semantics.trans (bounded_stage_eval α bounded v)

/-- The proper embedding preserves all bounded formulas of the
membership language, by restricting to transitive constructible stages. -/
theorem Witness.classMap_preserves_bounded {height κ W X U graph : V} (w : Witness height κ W X U graph)
    {n : Nat} {φ : SetTheorySemisentence n} (bounded : ℬ[∈, ℒₛₑₜ].Closure φ)
    (v : Fin n → ConstructiblePoint X) :
    φ.Evalb v ↔ φ.Evalb (w.classMap ∘ v) := by
  obtain ⟨α, parameters⟩ := containing_parameters v
  obtain ⟨b, g, bOrd, _, _, restriction, preserves⟩ := (stage_graphs X U).mp w.stages α α.ordinal
  let β := bOrd.toOrdinal
  obtain ⟨f, acts, elementary⟩ := restriction.elementary preserves
  let args (i : Fin n) : RelativeStage X α := ⟨(v i).val, parameters i⟩
  have source : includeStage X α ∘ args = v := funext fun _ => Subtype.ext rfl
  have target : includeStage X β ∘ (f ∘ args) = w.classMap ∘ v := by
    funext i
    let y := includeStage X β (f (args i))
    exact Subtype.ext ((w.class_image (v i).property).unique
      ⟨y.property, acts (args i)⟩ ⟨(w.classMap (v i)).property, w.classMap_at (v i)⟩)
  have before := (bounded_stage_truth α bounded args).symm
  have after := bounded_stage_truth β bounded (f ∘ args)
  have transfer := before.trans ((elementary _ args).trans after)
  rwa [source, target] at transfer

/-- The image of the proper map covers the constructible class by
membership. The image of a stage contains the original stage. -/
theorem Witness.classMap_cofinal {height κ lower X U graph : V} (w : Witness height κ lower X U graph)
    (y : ConstructiblePoint X) : ∃ x : ConstructiblePoint X, y.val ∈ (w.classMap x).val := by
  obtain ⟨α, ordinal, inStage⟩ := y.property
  obtain ⟨β, _, targetOrdinal, mapsOrdinal, mapsStage, _, _⟩ :=
    (stage_graphs X U).mp w.stages α ordinal
  let stage : ConstructiblePoint X :=
    ⟨relativeConstructibleStage X α, stage_in_class X ordinal.toOrdinal⟩
  have contained : y.val ∈ relativeConstructibleStage X β :=
    stages_subset X (w.ordinal_le_image ordinal.toOrdinal targetOrdinal.toOrdinal mapsOrdinal) y.val inStage
  have stageImage : (w.classMap stage).val = relativeConstructibleStage X β :=
    (w.class_image stage.property).unique
      ⟨(w.classMap stage).property, w.classMap_at stage⟩
      ⟨stage_in_class X targetOrdinal.toOrdinal, mapsStage⟩
  exact ⟨stage, stageImage.symm ▸ contained⟩

/-- Cofinality and bounded elementarity give full elementarity of the
proper map on its relative constructible class. -/
theorem Witness.classMap_elementary {height κ W X U graph : V} (w : Witness height κ W X U graph) :
    Elementary (fun a b : ConstructiblePoint X => a ∈ b) w.classMap := by
  letI := class_zf X
  intro n φ v
  have transfer := CofinalElementarity.cofinal_elementary w.classMap
    w.classMap_cofinal (fun bounded => w.classMap_preserves_bounded bounded) (toFormula φ) v
  exact (toFormula_eval φ v).symm.trans (transfer.trans (toFormula_eval φ (w.classMap ∘ v)))

theorem Witness.classMap_value {height κ W X U graph : V} (w : Witness height κ W X U graph)
    (a : ConstructiblePoint X) (y : V) (maps : MapAt X U a.val y) : (w.classMap a).val = y := by
  obtain ⟨α, ordinal, inside⟩ := a.property
  obtain ⟨_, _, _, _, _, restriction, _⟩ := (stage_graphs X U).mp w.stages α ordinal
  exact (restriction.map_unique inside).unique (w.classMap_at a) maps

theorem Witness.classMap_carrier {height κ W X U graph : V} (w : Witness height κ W X U graph) :
    w.classMap (basePoint X) = basePoint X :=
  Subtype.ext (w.classMap_value (basePoint X) X w.fixesCarrier)

section SetOperations

variable {X U height κ W graph : V} [(ConstructiblePoint X)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

local notation "ClassMem" => (fun (a b : ConstructiblePoint X) => a ∈ b)

theorem Witness.classMap_graph {f a b : ConstructiblePoint X} (w : Witness height κ W X U graph)
    (entry : At ClassMem f a b) : At ClassMem (w.classMap f) (w.classMap a) (w.classMap b) :=
  (SetTheoryMap.relation w.classMap_elementary OpenTuring.SetTheory.Coding.SetAssignments.at_defines ![f, a, b]).mp entry

theorem Witness.classMap_function {f A B : ConstructiblePoint X} (w : Witness height κ W X U graph)
    (function : f ∈ B ^ A) : w.classMap f ∈ w.classMap B ^ w.classMap A :=
  (SetTheoryMap.relation w.classMap_elementary OpenTuring.SetTheory.Graphs.functionGraph_defines ![f, B, A]).mp function

omit [(ConstructiblePoint X)↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
theorem Witness.classMap_subset {a b : ConstructiblePoint X} (w : Witness height κ W X U graph)
    (included : a ⊆ b) : w.classMap a ⊆ w.classMap b := by
  have defined : Defined (fun v : Fin 2 → ConstructiblePoint X => v 0 ⊆ v 1) isSubsetOf :=
    .mk fun v => by simp [isSubsetOf, subset_def]
  exact (SetTheoryMap.relation w.classMap_elementary defined ![a, b]).mp included

end SetOperations

end OpenTuring.Theory.I0.Iteration
