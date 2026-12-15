module
public import OpenTuring.Theory.NFU.GraphProjection
public import OpenTuring.Theory.NFU.FixedPoints

/-! Set operations on the fixed domain from stable-transitive fixedness.
Power sets use rank initiality. No ZF-model field is postulated. -/
@[expose] public section
namespace OpenTuring.Theory.NFU.SetModel
open OpenTuring.SetTheory.Arithmetic
open OpenTuring.SetTheory.Membership
open OpenTuring.Logic.FirstOrder.Internal
open NF (Definable)
variable {V : Type u} {S : V → Prop} {E : V → V → Prop} [Nonempty V]
variable (model : SetModel S E)

variable (stableFixed : ∀source, (∀x, E x source → model.IsGraphType x) → model.GraphStable source →
  model.GraphTransitive source → ∀x, E x source → model.GraphFixed x)
include stableFixed

theorem fixed_extensional : Extensional model.FixedMembership := by
  intro a b same
  apply Subtype.ext
  apply model.graphMembership_extensional a.property.1 b.property.1
  intro x
  constructor
  · intro member
    exact (same ⟨x,model.fixed_member stableFixed a.property member⟩).mp member
  · intro member
    exact (same ⟨x,model.fixed_member stableFixed b.property member⟩).mpr member

theorem fixedUnion_exists {a : V} (fixedA : model.GraphFixed a) :
    ∃u, model.GraphFixed u ∧ ∀x, model.GraphMembership x u ↔
      ∃y, model.GraphMembership y a ∧ model.GraphMembership x y := by
  have inA : Definable E (fun _ : Fin 2 => 0) (fun args => model.GraphMembership (args 0) a) :=
    ((model.graphMembership_defined (types := fun _ : Fin 2 => 0) 1 0 rfl).fix_first a).unaryPredicate
      (P := fun x => model.GraphMembership x a) 0
  have member : Definable E (fun _ : Fin 2 => 0)
      (fun args => model.GraphMembership (args 1) (args 0)) := model.graphMembership_defined 1 0 rfl
  obtain ⟨source,_,spec⟩ := model.set_exists
    (P := fun x => ∃y, model.GraphMembership y a ∧ model.GraphMembership x y) (inA.and member).ex_first
  have fixed : ∀x, E x source → model.GraphFixed x := by
    intro x member
    obtain ⟨y,inA,contains⟩ := (spec x).mp member
    exact model.fixed_member stableFixed (model.fixed_member stableFixed fixedA inA) contains
  obtain ⟨u,fixedU,members⟩ := model.graph_glue_fixed fixed
  exact ⟨u,fixedU,fun x => (members x).trans (spec x)⟩

theorem fixedPower_exists {a : V} (fixedA : model.GraphFixed a) :
    ∃p, model.GraphFixed p ∧ ∀x, model.GraphMembership x p ↔
      model.IsGraphType x ∧ Subset model.GraphMembership x a := by
  have subset : Definable E (fun _ : Fin 1 => 0)
      (fun args => Subset model.GraphMembership (args 0) a) :=
    (Definable.interpretedSubset (model.graphMembership_defined 0 1 rfl)
      (types := fun _ : Fin 2 => 0) 1 0 rfl).fix_first a
  obtain ⟨source,_,spec⟩ := model.set_exists
    (P := fun x => model.IsGraphType x ∧ Subset model.GraphMembership x a)
    ((model.isGraphType_defined _ 0).and subset)
  have fixed : ∀x, E x source → model.GraphFixed x := by
    intro x member
    obtain ⟨typeX,included⟩ := (spec x).mp member
    apply model.graphRank_initial_of_stableFixed stableFixed fixedA typeX
    apply model.graphRank_iff.mpr
    intro y edge
    exact ⟨y,included y edge,model.graphRank_refl y⟩
  obtain ⟨p,fixedP,members⟩ := model.graph_glue_fixed fixed
  exact ⟨p,fixedP,fun x => (members x).trans (spec x)⟩

/-- The neutral membership-operation contract is assembled from the actual
fixed witnesses, retaining the library's standard set-operation API. -/
theorem fixed_operations : Operations model.FixedMembership where
  extensional := model.fixed_extensional stableFixed
  emptySet := ⟨model.fixedEmpty,fun x => model.fixedEmpty_spec x.val⟩
  pairs := model.fixed_pairs
  powerSet := by
    intro a
    obtain ⟨p,fixedP,spec⟩ := model.fixedPower_exists stableFixed a.property
    refine ⟨⟨p,fixedP⟩,?_⟩
    intro x
    apply (spec x.val).trans
    constructor
    · intro h y member
      exact h.2 y.val member
    · intro included
      refine ⟨x.property.1,?_⟩
      intro y member
      exact included ⟨y,model.fixed_member stableFixed x.property member⟩ member
  unionSet := by
    intro a
    obtain ⟨u,fixedU,spec⟩ := model.fixedUnion_exists stableFixed a.property
    refine ⟨⟨u,fixedU⟩,?_⟩
    intro x
    apply (spec x.val).trans
    constructor
    · rintro ⟨y,inA,contains⟩
      exact ⟨⟨y,model.fixed_member stableFixed a.property inA⟩,inA,contains⟩
    · rintro ⟨y,inA,contains⟩
      exact ⟨y.val,inA,contains⟩

theorem fixed_foundation (a : model.FixedPoint) (nonempty : ∃x, model.FixedMembership x a) :
    ∃minimal, model.FixedMembership minimal a ∧
      ∀y, model.FixedMembership y a → ¬model.FixedMembership y minimal := by
  obtain ⟨source,_,spec⟩ := model.graph_members_exists a.val
  obtain ⟨x,member⟩ := nonempty
  obtain ⟨minimal,inside,least⟩ := model.graphMembership_wellFounded source
    ⟨x.val,(spec x.val).mpr member⟩
  have minimalMember := (spec minimal).mp inside
  refine ⟨⟨minimal,model.fixed_member stableFixed a.property minimalMember⟩,minimalMember,?_⟩
  intro y member
  exact least y.val ((spec y.val).mpr member)

end OpenTuring.Theory.NFU.SetModel
