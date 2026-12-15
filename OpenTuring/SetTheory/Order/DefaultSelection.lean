module
public import OpenTuring.SetTheory.Order.GlobalSelection

/-! Least selection from a represented domain, with its least member as
the fallback when the selection condition has no solution. This fixes the
default independently of any arbitrary ambient inhabitant. -/
@[expose] public section
namespace OpenTuring.SetTheory.Order.DefinableGlobalWellOrder
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable (order : DefinableGlobalWellOrder V)

theorem select_congr {R S : V → V → Prop} (rDefined : ℒₛₑₜ-relation[V] R)
    (sDefined : ℒₛₑₜ-relation[V] S) {x y : V} (same : ∀ z, R x z ↔ S y z) :
    order.select R rDefined x = order.select S sDefined y := by
  have first := order.select_selection rDefined x
  have second := order.select_selection sDefined y
  rcases first with ⟨firstIn,firstLeast⟩ | ⟨firstNone,firstEmpty⟩
  · rcases second with ⟨secondIn,secondLeast⟩ | ⟨secondNone,_⟩
    · rcases firstLeast _ ((same _).mpr secondIn) with eq | before
      · exact eq
      · rcases secondLeast _ ((same _).mp firstIn) with eq | after
        · exact eq.symm
        · exact (order.asymmetric before after).elim
    · exact (secondNone ⟨_,(same _).mp firstIn⟩).elim
  · rcases second with ⟨secondIn,_⟩ | ⟨_,secondEmpty⟩
    · exact (firstNone ⟨_,(same _).mpr secondIn⟩).elim
    · exact firstEmpty.trans secondEmpty.symm

noncomputable def leastMember (domain : V) : V :=
  order.select (fun domain output => output ∈ domain) (by definability) domain

theorem leastMember_defined : ℒₛₑₜ-function₁[V] order.leastMember :=
  order.select_defined (by definability)

theorem leastMember_mem {domain : V} (nonempty : ∃ output, output ∈ domain) :
    order.leastMember domain ∈ domain :=
  order.select_spec (by definability) domain nonempty

def DefaultCandidates (domain : V → V) (condition : V → V → Prop) (context output : V) : Prop :=
  output ∈ domain context ∧
    (condition context output ∨ ¬∃ candidate ∈ domain context, condition context candidate)

theorem defaultCandidates_defined {domain : V → V} {condition : V → V → Prop}
    (domainDefined : ℒₛₑₜ-function₁[V] domain) (conditionDefined : ℒₛₑₜ-relation[V] condition) :
    ℒₛₑₜ-relation[V] (DefaultCandidates domain condition) := by
  let _ := domainDefined
  let _ := conditionDefined
  unfold DefaultCandidates
  definability

noncomputable def pick (domain : V → V) (condition : V → V → Prop)
    (domainDefined : ℒₛₑₜ-function₁[V] domain) (conditionDefined : ℒₛₑₜ-relation[V] condition)
    (context : V) : V :=
  order.select (DefaultCandidates domain condition)
    (defaultCandidates_defined domainDefined conditionDefined) context

theorem pick_defined {domain : V → V} {condition : V → V → Prop}
    (domainDefined : ℒₛₑₜ-function₁[V] domain) (conditionDefined : ℒₛₑₜ-relation[V] condition) :
    ℒₛₑₜ-function₁[V] (order.pick domain condition domainDefined conditionDefined) :=
  order.select_defined (defaultCandidates_defined domainDefined conditionDefined)

theorem candidates_exist {domain : V → V} {condition : V → V → Prop} {context : V}
    (nonempty : ∃ output, output ∈ domain context) :
    ∃ output, DefaultCandidates domain condition context output := by
  classical
  by_cases witness : ∃ output ∈ domain context, condition context output
  · obtain ⟨output,inside,holds⟩ := witness
    exact ⟨output,inside,.inl holds⟩
  · obtain ⟨output,inside⟩ := nonempty
    exact ⟨output,inside,.inr witness⟩

theorem pick_mem {domain : V → V} {condition : V → V → Prop}
    (domainDefined : ℒₛₑₜ-function₁[V] domain) (conditionDefined : ℒₛₑₜ-relation[V] condition)
    {context : V} (nonempty : ∃ output, output ∈ domain context) :
    order.pick domain condition domainDefined conditionDefined context ∈ domain context :=
  (order.select_spec (defaultCandidates_defined domainDefined conditionDefined) context
    (candidates_exist nonempty)).1

theorem pick_spec {domain : V → V} {condition : V → V → Prop}
    (domainDefined : ℒₛₑₜ-function₁[V] domain) (conditionDefined : ℒₛₑₜ-relation[V] condition)
    {context : V} (witness : ∃ output ∈ domain context, condition context output) :
    condition context (order.pick domain condition domainDefined conditionDefined context) := by
  have selected := order.select_spec (defaultCandidates_defined domainDefined conditionDefined) context
    (candidates_exist ⟨witness.choose,witness.choose_spec.1⟩)
  exact selected.2.elim id (fun none => (none witness).elim)

theorem pick_least {domain : V → V} {condition : V → V → Prop}
    (domainDefined : ℒₛₑₜ-function₁[V] domain) (conditionDefined : ℒₛₑₜ-relation[V] condition)
    {context output : V} (inside : output ∈ domain context) (holds : condition context output) :
    order.pick domain condition domainDefined conditionDefined context = output ∨
      order.relation (order.pick domain condition domainDefined conditionDefined context) output := by
  rcases order.select_selection (defaultCandidates_defined domainDefined conditionDefined) context with
    ⟨_,least⟩ | ⟨none,_⟩
  · exact least output ⟨inside,.inl holds⟩
  · exact (none ⟨output,inside,.inl holds⟩).elim

theorem pick_fallback {domain : V → V} {condition : V → V → Prop}
    (domainDefined : ℒₛₑₜ-function₁[V] domain) (conditionDefined : ℒₛₑₜ-relation[V] condition)
    {context : V} (missing : ¬∃ output ∈ domain context, condition context output) :
    order.pick domain condition domainDefined conditionDefined context = order.leastMember (domain context) := by
  apply order.select_congr
  intro output
  simp only [DefaultCandidates,missing,not_false_eq_true,or_true,and_true]

theorem pick_congr {firstDomain secondDomain : V → V} {firstCondition secondCondition : V → V → Prop}
    (firstDomainDefined : ℒₛₑₜ-function₁[V] firstDomain) (secondDomainDefined : ℒₛₑₜ-function₁[V] secondDomain)
    (firstConditionDefined : ℒₛₑₜ-relation[V] firstCondition)
    (secondConditionDefined : ℒₛₑₜ-relation[V] secondCondition)
    {firstContext secondContext : V} (domains : firstDomain firstContext = secondDomain secondContext)
    (conditions : ∀ output ∈ firstDomain firstContext,
      firstCondition firstContext output ↔ secondCondition secondContext output) :
    order.pick firstDomain firstCondition firstDomainDefined firstConditionDefined firstContext =
      order.pick secondDomain secondCondition secondDomainDefined secondConditionDefined secondContext := by
  apply order.select_congr
  intro output
  unfold DefaultCandidates
  have existence : (∃ candidate ∈ firstDomain firstContext, firstCondition firstContext candidate) ↔
      ∃ candidate ∈ secondDomain secondContext, secondCondition secondContext candidate := by
    constructor
    · rintro ⟨candidate,inside,holds⟩
      exact ⟨candidate,domains ▸ inside,(conditions candidate inside).mp holds⟩
    · rintro ⟨candidate,inside,holds⟩
      have before := domains.symm ▸ inside
      exact ⟨candidate,before,(conditions candidate before).mpr holds⟩
  constructor
  · rintro ⟨inside,holds | none⟩
    · exact ⟨domains ▸ inside,.inl ((conditions output inside).mp holds)⟩
    · exact ⟨domains ▸ inside,.inr (fun there => none (existence.mpr there))⟩
  · rintro ⟨inside,holds | none⟩
    · have before := domains.symm ▸ inside
      exact ⟨before,.inl ((conditions output before).mpr holds)⟩
    · exact ⟨domains.symm ▸ inside,.inr (fun there => none (existence.mp there))⟩

end OpenTuring.SetTheory.Order.DefinableGlobalWellOrder
