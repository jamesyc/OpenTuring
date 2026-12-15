module
public import OpenTuring.SetTheory.Supported.TypedRelationsComprehension

/-! Bounded least witnesses for a fixed typed formula. Existence is only
needed for the witness specification; the operation is always defined and
uses the least element of its actual type when the condition has no witness. -/
@[expose] public section
namespace OpenTuring.SetTheory.Supported.Tower.TypedRelations
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.Logic.Membership
open OpenTuring.SetTheory.Order

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {order : DefinableGlobalWellOrder V} (ladder : ClosedLadder order) (top : Ordinal V)

theorem witnessCondition_defined {height n : Nat} {sorts : Fin n → Fin height} {candidate : Fin height}
    (formula : TypedFormula (Fin.cases candidate sorts)) (levels : Fin height → V) (parameters : Fin n → V) :
    ℒₛₑₜ-relation[V] (fun (_context : V) point => formula.Holds
      (pool ladder top) (types ladder top) (books ladder top) (decoders ladder top) levels (point :> parameters)) := by
  apply holds_uniform_defined
  · intro i
    exact Language.DefinableFunction.const (levels i)
  · intro i
    cases i using Fin.cases with
    | zero => exact Language.DefinableFunction.projection 1
    | succ i => exact Language.DefinableFunction.const (parameters i)

noncomputable def formulaWitness {height n : Nat} {sorts : Fin n → Fin height}
    (levels : Fin height → V) (candidate : Fin height)
    (formula : TypedFormula (Fin.cases candidate sorts)) (parameters : Fin n → V) : V :=
  order.pick (fun _ => value (types ladder top) (levels candidate))
    (fun _ point => formula.Holds (pool ladder top) (types ladder top) (books ladder top)
      (decoders ladder top) levels (point :> parameters))
    (Language.DefinableFunction.const _) (witnessCondition_defined ladder top formula levels parameters) 0

theorem formulaWitness_mem {height n : Nat} {sorts : Fin n → Fin height}
    (levels : Fin height → V) (candidate : Fin height)
    (formula : TypedFormula (Fin.cases candidate sorts)) (parameters : Fin n → V)
    (inside : levels candidate ∈ succ (top : V)) (proper : levels candidate ≠ 0) :
    formulaWitness ladder top levels candidate formula parameters ∈ value (types ladder top) (levels candidate) :=
  order.pick_mem (domain := fun _ : V => value (types ladder top) (levels candidate)) (context := (0 : V))
    (Language.DefinableFunction.const _)
    (witnessCondition_defined ladder top formula levels parameters) ⟨emptyPreobject,empty_mem ladder top inside proper⟩

theorem formulaWitness_spec {height n : Nat} {sorts : Fin n → Fin height}
    (levels : Fin height → V) (candidate : Fin height)
    (formula : TypedFormula (Fin.cases candidate sorts)) (parameters : Fin n → V)
    (witness : ∃ point ∈ value (types ladder top) (levels candidate),
      formula.Holds (pool ladder top) (types ladder top) (books ladder top) (decoders ladder top) levels (point :> parameters)) :
    formula.Holds (pool ladder top) (types ladder top) (books ladder top) (decoders ladder top) levels
      (formulaWitness ladder top levels candidate formula parameters :> parameters) :=
  order.pick_spec (Language.DefinableFunction.const _)
    (witnessCondition_defined ladder top formula levels parameters) witness

theorem formulaWitness_fallback {height n : Nat} {sorts : Fin n → Fin height}
    (levels : Fin height → V) (candidate : Fin height)
    (formula : TypedFormula (Fin.cases candidate sorts)) (parameters : Fin n → V)
    (missing : ¬∃ point ∈ value (types ladder top) (levels candidate),
      formula.Holds (pool ladder top) (types ladder top) (books ladder top) (decoders ladder top) levels (point :> parameters)) :
    formulaWitness ladder top levels candidate formula parameters =
      order.leastMember (value (types ladder top) (levels candidate)) :=
  order.pick_fallback (Language.DefinableFunction.const _)
    (witnessCondition_defined ladder top formula levels parameters) missing

theorem formulaWitness_uniform_defined {height n : Nat} {sorts : Fin n → Fin height}
    (candidate : Fin height) (formula : TypedFormula (Fin.cases candidate sorts))
    (levels : Fin height → V → V) (parameters : Fin n → V → V)
    (levelsDefined : ∀ i, ℒₛₑₜ-function₁[V] (levels i))
    (parametersDefined : ∀ i, ℒₛₑₜ-function₁[V] (parameters i)) :
    ℒₛₑₜ-function₁[V]
      (fun context => formulaWitness ladder top (fun i => levels i context) candidate formula (fun i => parameters i context)) := by
  let domain := fun context => value (types ladder top) (levels candidate context)
  let condition := fun context point => formula.Holds (pool ladder top) (types ladder top)
    (books ladder top) (decoders ladder top) (fun i => levels i context) (point :> fun i => parameters i context)
  have domainDefined : ℒₛₑₜ-function₁[V] domain :=
    Language.DefinableFunction₂.comp (Language.DefinableFunction.const _) (levelsDefined candidate)
  have conditionDefined : ℒₛₑₜ-relation[V] condition := by
    apply holds_uniform_defined
    · intro i
      exact Language.DefinableFunction₁.comp (hF := levelsDefined i) (Language.DefinableFunction.projection 0)
    · intro i
      cases i using Fin.cases with
      | zero => exact Language.DefinableFunction.projection 1
      | succ i =>
        exact Language.DefinableFunction₁.comp (hF := parametersDefined i) (Language.DefinableFunction.projection 0)
  have same (context : V) :
      formulaWitness ladder top (fun i => levels i context) candidate formula (fun i => parameters i context) =
        order.pick domain condition domainDefined conditionDefined context := by
    apply order.pick_congr
    · rfl
    · intro point _
      rfl
  exact (order.pick_defined domainDefined conditionDefined).of_iff fun v => by
    change v 0 = formulaWitness ladder top (fun i => levels i (v 1)) candidate formula (fun i => parameters i (v 1)) ↔ _
    rw [same]
    rfl

end OpenTuring.SetTheory.Supported.Tower.TypedRelations
