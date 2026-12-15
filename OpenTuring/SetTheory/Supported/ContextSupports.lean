module
public import OpenTuring.SetTheory.Supported.FiniteSupportSelection

/-! Uniform least-support selection for a definable family of actions.
The context is a represented parameter, so changing an internally coded
chain or placement does not require a new meta-level choice function. -/
@[expose] public section
namespace OpenTuring.SetTheory.Supported
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.Actions

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

def contextFixed (act : V → V → V → V) (parameter graph : V) : Prop :=
  act (kpair.π₁ parameter) graph (kpair.π₂ parameter) = kpair.π₂ parameter

theorem contextFixed_defined {act : V → V → V → V} (defined : ℒₛₑₜ-function₃[V] act) :
    ℒₛₑₜ-relation[V] (contextFixed act) := by
  let _ := defined
  unfold contextFixed
  definability

noncomputable def contextSupport (order : DefinableGlobalWellOrder V) (pool books : V)
    (height : V → V) (act : V → V → V → V)
    (actDefined : ℒₛₑₜ-function₃[V] act) (context object : V) : V :=
  selectFamilySupport order pool books (contextFixed act) (contextFixed_defined actDefined)
    (height context) ({⟨context,object⟩ₖ} : V)

theorem contextSupport_defined (order : DefinableGlobalWellOrder V) (pool books : V)
    {height : V → V} {act : V → V → V → V}
    (heightDefined : ℒₛₑₜ-function₁[V] height) (actDefined : ℒₛₑₜ-function₃[V] act) :
    ℒₛₑₜ-function₂[V] (contextSupport order pool books height act actDefined) := by
  let _ := heightDefined
  let _ := selectFamilySupport_defined order pool books (contextFixed_defined actDefined)
  unfold contextSupport
  definability

theorem contextSupport_spec (order : DefinableGlobalWellOrder V) (pool books : V)
    (height : V → V) {act : V → V → V → V} (actDefined : ℒₛₑₜ-function₃[V] act)
    {context object : V}
    (existsLeast : ∃ support,
      ClosedFiniteSupport pool books (height context) (fun graph => act context graph object = object) support ∧
        ∀ other, ClosedFiniteSupport pool books (height context)
          (fun graph => act context graph object = object) other → support ⊆ other) :
    ClosedFiniteSupport pool books (height context) (fun graph => act context graph object = object)
      (contextSupport order pool books height act actDefined context object) := by
  have fixed : (fun graph => ∀ parameter ∈ ({⟨context,object⟩ₖ} : V), contextFixed act parameter graph) =
      (fun graph => act context graph object = object) := by
    funext graph
    apply propext
    simp only [mem_singleton_iff,forall_eq,contextFixed,kpair.π₁_kpair,kpair.π₂_kpair]
  have existsFamily : ∃ support,
      LeastFamilySupport pool books (height context) (contextFixed act) ({⟨context,object⟩ₖ} : V) support := by
    simpa only [LeastFamilySupport,fixed] using existsLeast
  have selected := selectFamilySupport_spec order pool books (contextFixed_defined actDefined) existsFamily
  simpa only [LeastFamilySupport,fixed,contextSupport] using selected.1

end OpenTuring.SetTheory.Supported
