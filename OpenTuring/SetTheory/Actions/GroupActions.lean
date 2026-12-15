module
public import OpenTuring.SetTheory.Actions.Support

/-! Actions of represented permutation groups on a definable domain.
Point stabilizers and transported supports follow from the group laws. -/
@[expose] public section

namespace OpenTuring.SetTheory.Actions

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Graphs

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]

structure GroupAction (carrier family : V) (domain : V → Prop) (act : V → V → V) : Prop where
  preserves : ∀ graph ∈ family, ∀ object, domain object → domain (act graph object)
  identity : ∀ object, domain object → act (SetTheory.identity carrier) object = object
  compose : ∀ first ∈ family, ∀ second ∈ family, ∀ object, domain object →
    act (SetTheory.compose first second) object = act second (act first object)

theorem Permutation.inverse_of_compose {carrier first second : V}
    (one : Permutation carrier first) (two : Permutation carrier second)
    (inverse : SetTheory.compose first second = SetTheory.identity carrier) : second = reverseGraph first := by
  apply function_ext two.function one.reverse.function
  intro source sourceIn target _ entry
  obtain ⟨previous, before⟩ := mem_range_iff.mp (one.onto.symm ▸ sourceIn)
  have combined : (⟨previous, target⟩ₖ : V) ∈ SetTheory.identity carrier :=
    inverse ▸ kpair_mem_compose_iff.mpr ⟨source, before, entry⟩
  have same := (kpair_mem_identity_iff.mp combined).2
  exact reverseGraph_entry.mpr (same ▸ before)

theorem GroupAction.reverse_apply {carrier family : V} {domain : V → Prop} {act : V → V → V}
    (action : GroupAction carrier family domain act) (group : PermutationFamily carrier family)
    {graph object : V} (member : graph ∈ family) (typed : domain object) :
    act (reverseGraph graph) (act graph object) = object := by
  have composition := action.compose graph member (reverseGraph graph) (group.reverse_mem graph member) object typed
  rw [(group.permutation graph member).compose_reverse, action.identity object typed] at composition
  exact composition.symm

theorem GroupAction.apply_reverse {carrier family : V} {domain : V → Prop} {act : V → V → V}
    (action : GroupAction carrier family domain act) (group : PermutationFamily carrier family)
    {graph object : V} (member : graph ∈ family) (typed : domain object) :
    act graph (act (reverseGraph graph) object) = object := by
  have composition := action.compose (reverseGraph graph) (group.reverse_mem graph member) graph member object typed
  rw [(group.permutation graph member).reverse_compose, action.identity object typed] at composition
  exact composition.symm

theorem GroupAction.stabilizer {carrier family : V} {domain : V → Prop} {act : V → V → V}
    (action : GroupAction carrier family domain act) (group : PermutationFamily carrier family)
    {object : V} (typed : domain object) : SubgroupPredicate family (fun graph => act graph object = object) := by
  constructor
  · intro first firstIn firstFixed second secondIn secondFixed
    rw [action.compose first firstIn second secondIn object typed, firstFixed, secondFixed]
  · intro graph member fixed
    have inverse := action.reverse_apply group member typed
    rwa [fixed] at inverse

theorem GroupAction.transport_support {carrier family source moving object : V}
    {domain : V → Prop} {act : V → V → V}
    (action : GroupAction carrier family domain act) (group : PermutationFamily carrier family)
    (typed : domain object) (support : Supports family (fun graph => act graph object = object) source)
    (included : source ⊆ carrier) (movingIn : moving ∈ family) :
    Supports family (fun graph => act graph (act moving object) = act moving object) (image moving source) := by
  intro graph graphIn fixed
  let conjugate := SetTheory.compose (SetTheory.compose moving graph) (reverseGraph moving)
  have inverseIn := group.reverse_mem moving movingIn
  have firstIn := group.compose_mem moving movingIn graph graphIn
  have conjugateIn : conjugate ∈ family := group.compose_mem _ firstIn _ inverseIn
  have conjugateFixes : Fixes conjugate source := by
    intro point pointIn
    obtain ⟨target, _, edge⟩ := exists_of_mem_function (group.permutation moving movingIn).function
      point (included point pointIn)
    have imageIn := mem_relationImage.mpr ⟨point, pointIn, edge⟩
    exact kpair_mem_compose_iff.mpr ⟨target,
      kpair_mem_compose_iff.mpr ⟨target, edge, fixed target imageIn⟩, reverseGraph_entry.mpr edge⟩
  have conjugateFixed := support conjugate conjugateIn conjugateFixes
  have composition := action.compose (SetTheory.compose moving graph) firstIn
    (reverseGraph moving) inverseIn object typed
  rw [action.compose moving movingIn graph graphIn object typed] at composition
  have reverseFixed := composition.symm.trans conjugateFixed
  have forward := congrArg (act moving) reverseFixed
  rw [action.apply_reverse group movingIn
    (action.preserves graph graphIn _ (action.preserves moving movingIn object typed))] at forward
  exact forward

end OpenTuring.SetTheory.Actions
