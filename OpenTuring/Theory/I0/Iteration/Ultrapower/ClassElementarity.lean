module
public import OpenTuring.Theory.I0.Iteration.Ultrapower.ClassMap
public import OpenTuring.Theory.I0.ClassMap
public import OpenTuring.SetTheory.Classes.Coded.MapOperations
public import OpenTuring.Theory.I0.Iteration.Rank.PowerRestriction

public section

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Classes (ConstructiblePoint basePoint RelativeStage includeStage relativeConstructibleStage)

namespace OpenTuring.Theory.I0.Iteration

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Coding.AssignmentCode (At)
open OpenTuring.SetTheory.Coding.SetElementarity (domainMem)
open OpenTuring.FirstOrder.MembershipFragment (Elementary)
open OpenTuring.FirstOrder.MembershipFragment (lower lower_eval toFormula toFormula_eval)
open OpenTuring.SetTheory.RelativeHierarchy

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

attribute [local instance] stageSetStructure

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
  exact semantics.trans (I0.bounded_stage_eval α bounded v)

/-- The proper embedding preserves all bounded formulas of the
membership language, by restricting to transitive constructible stages. -/
theorem Witness.classMap_preserves_bounded {height κ W X U graph : V} (w : Witness height κ W X U graph)
    {n : Nat} {φ : SetTheorySemisentence n} (bounded : ℬ[∈, ℒₛₑₜ].Closure φ)
    (v : Fin n → ConstructiblePoint X) :
    φ.Evalb v ↔ φ.Evalb (w.classMap ∘ v) :=
  I0.Witness.classMap_preserves_bounded w bounded v

/-- The image of the proper map covers the constructible class by
membership. The image of a stage contains the original stage. -/
theorem Witness.classMap_cofinal {height κ lower X U graph : V} (w : Witness height κ lower X U graph)
    (y : ConstructiblePoint X) : ∃ x : ConstructiblePoint X, y.val ∈ (w.classMap x).val :=
  I0.Witness.classMap_cofinal w y

/-- Change the formula language, retaining the original map and valuation. -/
theorem Witness.classMap_elementary {height κ W X U graph : V} (w : Witness height κ W X U graph) :
    Elementary (fun a b : ConstructiblePoint X => a ∈ b) w.classMap := by
  intro n φ v
  have transfer := I0.Witness.classMap_elementary w (toFormula φ) v
  exact (toFormula_eval φ v).symm.trans (transfer.trans (toFormula_eval φ (w.classMap ∘ v)))

theorem Witness.classMap_value {height κ W X U graph : V} (w : Witness height κ W X U graph)
    (a : ConstructiblePoint X) (y : V) (maps : MapAt X U a.val y) : (w.classMap a).val = y :=
  I0.Witness.classMap_value w a maps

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
