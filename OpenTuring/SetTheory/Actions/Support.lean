module
public import OpenTuring.SetTheory.Actions.Permutations

/-! Support relative to an internally represented permutation group.
The fixed-object predicate is used only through subgroup laws, so the
same results apply to ordinary and derivative actions. -/
@[expose] public section

namespace OpenTuring.SetTheory.Actions

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Graphs

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]

structure PermutationFamily (carrier family : V) : Prop where
  permutation : ∀ graph ∈ family, Permutation carrier graph
  identity_mem : SetTheory.identity carrier ∈ family
  compose_mem : ∀ first ∈ family, ∀ second ∈ family, SetTheory.compose first second ∈ family
  reverse_mem : ∀ graph ∈ family, reverseGraph graph ∈ family

structure SubgroupPredicate (family : V) (H : V → Prop) : Prop where
  compose : ∀ first ∈ family, H first → ∀ second ∈ family, H second → H (SetTheory.compose first second)
  reverse : ∀ graph ∈ family, H graph → H (reverseGraph graph)

def Supports (family : V) (H : V → Prop) (points : V) : Prop :=
  ∀ graph ∈ family, Fixes graph points → H graph

theorem supports_defined (family : V) {H : V → Prop} (defined : ℒₛₑₜ-predicate[V] H) :
    ℒₛₑₜ-predicate[V] (Supports family H) := by
  let _ := fixes_defined (V := V)
  let _ := defined
  unfold Supports
  definability

theorem Supports.mono {family first second : V} {H : V → Prop}
    (support : Supports family H first) (included : first ⊆ second) : Supports family H second :=
  fun graph member fixed => support graph member (fixed.mono included)

theorem Permutation.conjugation_cancel {carrier moving graph : V}
    (move : Permutation carrier moving) (perm : Permutation carrier graph) :
    SetTheory.compose
      (SetTheory.compose (reverseGraph moving) (SetTheory.compose (SetTheory.compose moving graph) (reverseGraph moving)))
      moving = graph := by
  let _ := IsFunction.of_mem move.function
  apply function_ext ((move.reverse.compose ((move.compose perm).compose move.reverse)).compose move).function perm.function
  intro x _ y _ entry
  obtain ⟨b, before, last⟩ := kpair_mem_compose_iff.mp entry
  obtain ⟨a, reverseEdge, conjugate⟩ := kpair_mem_compose_iff.mp before
  obtain ⟨d, initial, inverseEdge⟩ := kpair_mem_compose_iff.mp conjugate
  obtain ⟨c, first, middle⟩ := kpair_mem_compose_iff.mp initial
  have firstSame : c = x := IsFunction.unique first (reverseGraph_entry.mp reverseEdge)
  have lastSame : d = y := IsFunction.unique (reverseGraph_entry.mp inverseEdge) last
  exact firstSame ▸ lastSame ▸ middle

theorem Supports.transport {carrier family source moving : V} {H : V → Prop}
    (group : PermutationFamily carrier family) (subgroup : SubgroupPredicate family H)
    (support : Supports family H source) (included : source ⊆ carrier) (movingIn : moving ∈ family) (movingFixed : H moving) :
    Supports family H (image moving source) := by
  intro graph graphIn fixed
  let conjugate := SetTheory.compose (SetTheory.compose moving graph) (reverseGraph moving)
  have inverseIn := group.reverse_mem moving movingIn
  have firstIn := group.compose_mem moving movingIn graph graphIn
  have conjugateIn : conjugate ∈ family := group.compose_mem _ firstIn _ inverseIn
  have conjugateFixes : Fixes conjugate source := by
    intro point pointIn
    have typed : point ∈ carrier := included point pointIn
    obtain ⟨target, _, edge⟩ := exists_of_mem_function (group.permutation moving movingIn).function point typed
    have imageIn : target ∈ image moving source := mem_relationImage.mpr ⟨point, pointIn, edge⟩
    exact kpair_mem_compose_iff.mpr ⟨target,
      kpair_mem_compose_iff.mpr ⟨target, edge, fixed target imageIn⟩, reverseGraph_entry.mpr edge⟩
  have conjugateFixed := support conjugate conjugateIn conjugateFixes
  have inverseFixed := subgroup.reverse moving movingIn movingFixed
  have finalFixed := subgroup.compose _ (group.compose_mem _ inverseIn _ conjugateIn)
    (subgroup.compose _ inverseIn inverseFixed _ conjugateIn conjugateFixed) _ movingIn movingFixed
  exact (Permutation.conjugation_cancel (group.permutation moving movingIn)
    (group.permutation graph graphIn)) ▸ finalFixed

end OpenTuring.SetTheory.Actions
