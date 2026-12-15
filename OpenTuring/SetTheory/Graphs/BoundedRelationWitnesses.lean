module
public import OpenTuring.SetTheory.Graphs.RelationWitnesses
public import OpenTuring.SetTheory.Order.DefaultSelection
public import OpenTuring.SetTheory.Recursion.DefinableConditionals
import Mathlib.Tactic.FinCases

/-! Bounded witnesses for failure of totality and coherent components of
failure of equality reflection. The output domain and all relation data
vary definably with one represented context. -/
@[expose] public section
namespace OpenTuring.SetTheory.Graphs.RelationBijection
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Recursion

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

def Missing (source target : V → V) (relation : V → V → V → Prop) (context point : V) : Prop :=
  point ∈ source context ∧ ¬∃ other ∈ target context, relation context point other

theorem missing_defined {source target : V → V} {relation : V → V → V → Prop}
    (sourceDefined : ℒₛₑₜ-function₁[V] source) (targetDefined : ℒₛₑₜ-function₁[V] target)
    (relationDefined : ℒₛₑₜ-relation₃[V] relation) : ℒₛₑₜ-relation[V] (Missing source target relation) := by
  let _ := sourceDefined
  let _ := targetDefined
  let _ := relationDefined
  unfold Missing
  definability

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
theorem missing_exists {source target : V → V} {relation : V → V → V → Prop} {context : V}
    (fails : ¬Total (source context) (target context) (relation context)) :
    ∃ point, Missing source target relation context point := by
  classical
  unfold Total at fails
  push Not at fails
  obtain ⟨point,inside,missing⟩ := fails
  exact ⟨point,inside,fun ⟨other,otherIn,edge⟩ => missing other otherIn edge⟩

noncomputable def totalityWitness (order : DefinableGlobalWellOrder V)
    (domain source target : V → V) (relation : V → V → V → Prop)
    (domainDefined : ℒₛₑₜ-function₁[V] domain)
    (sourceDefined : ℒₛₑₜ-function₁[V] source) (targetDefined : ℒₛₑₜ-function₁[V] target)
    (relationDefined : ℒₛₑₜ-relation₃[V] relation) (context : V) : V :=
  order.pick domain (Missing source target relation) domainDefined
    (missing_defined sourceDefined targetDefined relationDefined) context

theorem totalityWitness_defined (order : DefinableGlobalWellOrder V)
    {domain source target : V → V} {relation : V → V → V → Prop}
    (domainDefined : ℒₛₑₜ-function₁[V] domain)
    (sourceDefined : ℒₛₑₜ-function₁[V] source) (targetDefined : ℒₛₑₜ-function₁[V] target)
    (relationDefined : ℒₛₑₜ-relation₃[V] relation) :
    ℒₛₑₜ-function₁[V] (totalityWitness order domain source target relation domainDefined sourceDefined targetDefined relationDefined) :=
  order.pick_defined domainDefined (missing_defined sourceDefined targetDefined relationDefined)

theorem totalityWitness_mem (order : DefinableGlobalWellOrder V)
    {domain source target : V → V} {relation : V → V → V → Prop}
    (domainDefined : ℒₛₑₜ-function₁[V] domain)
    (sourceDefined : ℒₛₑₜ-function₁[V] source) (targetDefined : ℒₛₑₜ-function₁[V] target)
    (relationDefined : ℒₛₑₜ-relation₃[V] relation) {context : V}
    (nonempty : ∃ point, point ∈ domain context) :
    totalityWitness order domain source target relation domainDefined sourceDefined targetDefined relationDefined context ∈ domain context :=
  order.pick_mem domainDefined (missing_defined sourceDefined targetDefined relationDefined) nonempty

theorem totalityWitness_spec (order : DefinableGlobalWellOrder V)
    {domain source target : V → V} {relation : V → V → V → Prop}
    (domainDefined : ℒₛₑₜ-function₁[V] domain)
    (sourceDefined : ℒₛₑₜ-function₁[V] source) (targetDefined : ℒₛₑₜ-function₁[V] target)
    (relationDefined : ℒₛₑₜ-relation₃[V] relation) {context : V}
    (bounded : source context ⊆ domain context)
    (fails : ¬Total (source context) (target context) (relation context)) :
    Missing source target relation context
      (totalityWitness order domain source target relation domainDefined sourceDefined targetDefined relationDefined context) := by
  apply order.pick_spec domainDefined (missing_defined sourceDefined targetDefined relationDefined)
  obtain ⟨point,inside,missing⟩ := missing_exists fails
  exact ⟨point,bounded _ inside,inside,missing⟩

noncomputable def component (slot : Fin 4) (tuple : V) : V :=
  ![firstSource tuple,firstTarget tuple,secondSource tuple,secondTarget tuple] slot

theorem component_defined (slot : Fin 4) : ℒₛₑₜ-function₁[V] (component (V := V) slot) := by
  fin_cases slot
  all_goals unfold component firstSource firstTarget secondSource secondTarget
  all_goals definability

theorem component_mem {source target : V → V} {relation : V → V → V → Prop} {context tuple domain : V}
    (sourceBound : source context ⊆ domain) (targetBound : target context ⊆ domain)
    (failure : Failure source target relation context tuple) (slot : Fin 4) : component slot tuple ∈ domain := by
  fin_cases slot
  · exact sourceBound _ failure.1
  · exact targetBound _ failure.2.1
  · exact sourceBound _ failure.2.2.1
  · exact targetBound _ failure.2.2.2.1

noncomputable def failureComponent (order : DefinableGlobalWellOrder V)
    (source target fallback : V → V) (relation : V → V → V → Prop)
    (sourceDefined : ℒₛₑₜ-function₁[V] source) (targetDefined : ℒₛₑₜ-function₁[V] target)
    (relationDefined : ℒₛₑₜ-relation₃[V] relation) (slot : Fin 4) (context : V) : V :=
  open Classical in
  if ∃ tuple, Failure source target relation context tuple then
    component slot (counterexample order source target relation sourceDefined targetDefined relationDefined context)
  else fallback context

theorem failureComponent_defined (order : DefinableGlobalWellOrder V)
    {source target fallback : V → V} {relation : V → V → V → Prop}
    (sourceDefined : ℒₛₑₜ-function₁[V] source) (targetDefined : ℒₛₑₜ-function₁[V] target)
    (relationDefined : ℒₛₑₜ-relation₃[V] relation) (fallbackDefined : ℒₛₑₜ-function₁[V] fallback) (slot : Fin 4) :
    ℒₛₑₜ-function₁[V] (failureComponent order source target fallback relation sourceDefined targetDefined relationDefined slot) := by
  unfold failureComponent
  apply conditional_defined
  · let _ := failure_defined sourceDefined targetDefined relationDefined
    definability
  · exact Language.DefinableFunction₁.comp (hF := component_defined slot)
      (counterexample_defined order sourceDefined targetDefined relationDefined)
  · exact fallbackDefined

theorem failureComponent_spec (order : DefinableGlobalWellOrder V)
    {source target fallback : V → V} {relation : V → V → V → Prop}
    (sourceDefined : ℒₛₑₜ-function₁[V] source) (targetDefined : ℒₛₑₜ-function₁[V] target)
    (relationDefined : ℒₛₑₜ-relation₃[V] relation) {context : V}
    (fails : ¬ReflectsEquality (source context) (target context) (relation context)) :
    ∃ tuple, Failure source target relation context tuple ∧
      ∀ slot, failureComponent order source target fallback relation sourceDefined targetDefined relationDefined slot context =
        component slot tuple := by
  classical
  refine ⟨counterexample order source target relation sourceDefined targetDefined relationDefined context,
    counterexample_spec order sourceDefined targetDefined relationDefined fails,?_⟩
  intro slot
  simp only [failureComponent,(failure_exists_iff context).mpr fails,ite_true]

theorem failureComponent_mem (order : DefinableGlobalWellOrder V)
    {source target fallback : V → V} {relation : V → V → V → Prop}
    (sourceDefined : ℒₛₑₜ-function₁[V] source) (targetDefined : ℒₛₑₜ-function₁[V] target)
    (relationDefined : ℒₛₑₜ-relation₃[V] relation) {context domain : V}
    (sourceBound : source context ⊆ domain) (targetBound : target context ⊆ domain)
    (fallbackIn : fallback context ∈ domain) (slot : Fin 4) :
    failureComponent order source target fallback relation sourceDefined targetDefined relationDefined slot context ∈ domain := by
  classical
  by_cases existsFailure : ∃ tuple, Failure source target relation context tuple
  · simp only [failureComponent,existsFailure,ite_true]
    exact component_mem sourceBound targetBound
      (counterexample_spec order sourceDefined targetDefined relationDefined ((failure_exists_iff context).mp existsFailure)) slot
  · simpa only [failureComponent,existsFailure,ite_false] using fallbackIn

end OpenTuring.SetTheory.Graphs.RelationBijection
