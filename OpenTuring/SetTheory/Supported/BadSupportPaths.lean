module
public import OpenTuring.SetTheory.Supported.ContextSupports
public import OpenTuring.SetTheory.Supported.SupportPathUnion
public import OpenTuring.SetTheory.Supported.MarkedRigidity

/-! A definable finite set of obstructing levels for pointwise support.
If a specified setwise support fails to fix every member, select an actual
unsupported member and the least closed finite support of that member.
The union of its token paths is the obstruction set used by marker rigidity.
All choices vary uniformly with a represented context. -/
@[expose] public section
namespace OpenTuring.SetTheory.Supported.BadSupport
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.Actions

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable (order : DefinableGlobalWellOrder V) (pool books : V)
variable (height members base : V → V) (act : V → V → V → V)
variable (heightDefined : ℒₛₑₜ-function₁[V] height)
variable (membersDefined : ℒₛₑₜ-function₁[V] members)
variable (baseDefined : ℒₛₑₜ-function₁[V] base)
variable (actDefined : ℒₛₑₜ-function₃[V] act)

def Unsupported (context object : V) : Prop :=
  object ∈ members context ∧
    ¬Supports (automorphisms pool books (height context))
      (fun graph => act context graph object = object) (base context)

include heightDefined membersDefined baseDefined actDefined in
theorem unsupported_defined :
    ℒₛₑₜ-relation[V] (Unsupported pool books height members base act) := by
  let _ := heightDefined
  let _ := membersDefined
  let _ := baseDefined
  let _ := actDefined
  let _ := fixes_defined (V := V)
  let _ := automorphisms_defines (V := V) |>.to_definable
  unfold Unsupported Supports
  definability

noncomputable def member (context : V) : V :=
  order.select (Unsupported pool books height members base act)
    (unsupported_defined pool books height members base act heightDefined membersDefined baseDefined actDefined) context

theorem member_defined : ℒₛₑₜ-function₁[V]
    (member order pool books height members base act heightDefined membersDefined baseDefined actDefined) :=
  order.select_defined (unsupported_defined pool books height members base act
    heightDefined membersDefined baseDefined actDefined)

noncomputable def ownSupport (context : V) : V :=
  contextSupport order pool books height act actDefined context
    (member order pool books height members base act heightDefined membersDefined baseDefined actDefined context)

theorem ownSupport_defined : ℒₛₑₜ-function₁[V]
    (ownSupport order pool books height members base act heightDefined membersDefined baseDefined actDefined) := by
  let _ := contextSupport_defined order pool books heightDefined actDefined
  let _ := member_defined order pool books height members base act heightDefined membersDefined baseDefined actDefined
  unfold ownSupport
  definability

noncomputable def paths (context : V) : V :=
  sep
    (supportPathUnion
      (ownSupport order pool books height members base act heightDefined membersDefined baseDefined actDefined context))
    (fun _ : V => ∃ object, Unsupported pool books height members base act context object)
    (by
      let _ := unsupported_defined pool books height members base act
        heightDefined membersDefined baseDefined actDefined
      definability)

theorem paths_defined : ℒₛₑₜ-function₁[V]
    (paths order pool books height members base act heightDefined membersDefined baseDefined actDefined) := by
  let _ := ownSupport_defined order pool books height members base act heightDefined membersDefined baseDefined actDefined
  let _ := supportPathUnion_defined (V := V)
  let _ := unsupported_defined pool books height members base act heightDefined membersDefined baseDefined actDefined
  have reads : ℒₛₑₜ-relation[V] (fun output context : V =>
      ∀ marker, marker ∈ output ↔
        marker ∈ supportPathUnion
          (ownSupport order pool books height members base act heightDefined membersDefined baseDefined actDefined context) ∧
          ∃ object, Unsupported pool books height members base act context object) := by definability
  exact reads.of_iff fun v => by
    change v 0 = paths order pool books height members base act
      heightDefined membersDefined baseDefined actDefined (v 1) ↔ _
    rw [mem_ext_iff]
    simp only [paths,mem_sep_iff]

theorem member_spec {context : V}
    (existsBad : ∃ object, Unsupported pool books height members base act context object) :
    Unsupported pool books height members base act context
      (member order pool books height members base act heightDefined membersDefined baseDefined actDefined context) :=
  order.select_spec (unsupported_defined pool books height members base act
    heightDefined membersDefined baseDefined actDefined) context existsBad

theorem paths_eq {context : V}
    (existsBad : ∃ object, Unsupported pool books height members base act context object) :
    paths order pool books height members base act heightDefined membersDefined baseDefined actDefined context =
      supportPathUnion
        (ownSupport order pool books height members base act heightDefined membersDefined baseDefined actDefined context) := by
  apply mem_ext_iff.mpr
  intro marker
  simp only [paths,mem_sep_iff,existsBad,and_true]

theorem paths_empty {context : V}
    (none : ¬∃ object, Unsupported pool books height members base act context object) :
    paths order pool books height members base act heightDefined membersDefined baseDefined actDefined context = ∅ := by
  apply mem_ext_iff.mpr
  intro marker
  simp only [paths,mem_sep_iff,none,and_false,not_mem_empty,iff_self]

theorem ownSupport_spec {context : V}
    (existsBad : ∃ object, Unsupported pool books height members base act context object)
    (individual : ∀ object ∈ members context, ∃ support,
      ClosedFiniteSupport pool books (height context) (fun graph => act context graph object = object) support ∧
        ∀ other, ClosedFiniteSupport pool books (height context)
          (fun graph => act context graph object = object) other → support ⊆ other) :
    ClosedFiniteSupport pool books (height context)
      (fun graph => act context graph
        (member order pool books height members base act heightDefined membersDefined baseDefined actDefined context) =
        member order pool books height members base act heightDefined membersDefined baseDefined actDefined context)
      (ownSupport order pool books height members base act heightDefined membersDefined baseDefined actDefined context) :=
  contextSupport_spec order pool books height actDefined
    (individual _ (member_spec order pool books height members base act
      heightDefined membersDefined baseDefined actDefined existsBad).1)

theorem paths_finite {context : V}
    (individual : ∀ object ∈ members context, ∃ support,
      ClosedFiniteSupport pool books (height context) (fun graph => act context graph object = object) support ∧
        ∀ other, ClosedFiniteSupport pool books (height context)
          (fun graph => act context graph object = object) other → support ⊆ other) :
    InternallyFinite
      (paths order pool books height members base act heightDefined membersDefined baseDefined actDefined context) := by
  classical
  by_cases existsBad : ∃ object, Unsupported pool books height members base act context object
  · rw [paths_eq order pool books height members base act heightDefined membersDefined baseDefined actDefined existsBad]
    have supported := ownSupport_spec order pool books height members base act
      heightDefined membersDefined baseDefined actDefined existsBad individual
    exact supportPathUnion_finite supported.2.1 supported.1.1
  · rw [paths_empty order pool books height members base act heightDefined membersDefined baseDefined actDefined existsBad]
    exact InternallyFinite.empty

theorem rigid_all {context frame marker : V} {domain : V → Prop}
    (closed : ClosedPool order pool) (index : height context ∈ pool)
    (action : GroupAction (tokens pool (height context)) (automorphisms pool books (height context))
      domain (act context))
    (typed : ∀ object ∈ members context, domain object)
    (baseClosed : ClosedTokens pool books (height context) (base context))
    (baseFinite : InternallyFinite (base context))
    (setSupport : ∀ graph ∈ automorphisms pool books (height context), Fixes graph (base context) →
      ∀ object ∈ members context, act context graph object ∈ members context)
    (frameClosed : ClosedTokens pool books (height context) frame) (frameFinite : InternallyFinite frame)
    (markedSupports : ∀ object ∈ members context, ∃ marked,
      ClosedTokens pool books (height context) marked ∧ InternallyFinite marked ∧
      (∀ token ∈ marked, marker ∈ tokenPath token) ∧
      Supports (automorphisms pool books (height context))
        (fun graph => act context graph object = object) (frame ∪ marked))
    (individual : ∀ object ∈ members context, ∃ support,
      ClosedFiniteSupport pool books (height context) (fun graph => act context graph object = object) support ∧
        ∀ other, ClosedFiniteSupport pool books (height context)
          (fun graph => act context graph object = object) other → support ⊆ other)
    (absent : marker ∉
      paths order pool books height members base act heightDefined membersDefined baseDefined actDefined context) :
    ∀ object ∈ members context,
      Supports (automorphisms pool books (height context))
        (fun graph => act context graph object = object) (base context) := by
  classical
  have noBad : ¬∃ object, Unsupported pool books height members base act context object := by
    intro existsBad
    have bad := member_spec order pool books height members base act
      heightDefined membersDefined baseDefined actDefined existsBad
    have own := ownSupport_spec order pool books height members base act
      heightDefined membersDefined baseDefined actDefined existsBad individual
    have unmarked := marker_absent_iff.mp
      ((paths_eq order pool books height members base act
        heightDefined membersDefined baseDefined actDefined existsBad) ▸ absent)
    exact bad.2 (marked_support_rigidity closed index action typed baseClosed baseFinite setSupport
      frameClosed frameFinite markedSupports bad.1 own.1 own.2.1 own.2.2 unmarked)
  intro object inside
  by_contra unsupported
  exact noBad ⟨object,inside,unsupported⟩

end OpenTuring.SetTheory.Supported.BadSupport
