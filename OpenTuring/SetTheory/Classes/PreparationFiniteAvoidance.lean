module
public import OpenTuring.SetTheory.Classes.PreparationSyntax
public import OpenTuring.SetTheory.Membership.FoundationGraphs
public import OpenTuring.SetTheory.Order.FiniteSets
public import OpenTuring.SetTheory.Graphs.ReverseGraph

/-! The internally long samples supplied by preparation escape every
internally finite obstruction set. For a homogeneous marker-membership
bit in a fixed obstruction set, this forces the bit to be false. -/
@[expose] public section
namespace OpenTuring.SquareRepresentation.SquareContext
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.Calculus.RelationEquations
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Graphs
open OpenTuring.SetTheory.Membership OpenTuring.SetTheory.Arithmetic

variable {A : Type u} {V : Type} {M : Algebra A} (N : SquareContext M V)
variable [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem OrderTypeWitness.height_cardLE (membership : ∀ x y : V, N.mem x y ↔ x ∈ y)
    {sample height graph : V} (witness : N.OrderTypeWitness N.mem sample height graph)
    (ordinals : ∀ x, N.mem x sample → OpenTuring.SetTheory.Membership.Ordinal N.mem x) :
    height ≤# sample := by
  have same : N.mem = (fun x y : V => x ∈ y) := funext fun x => funext fun y => propext (membership x y)
  have atRead (x y : V) : At N.mem graph x y ↔ (⟨x, y⟩ₖ : V) ∈ graph := by
    rw [same]
    exact OpenTuring.SetTheory.Arithmetic.at_iff graph x y
  have function : IsFunction graph ∧ SetTheory.domain graph = sample := by
    have onDomain := witness.functionOn
    rw [same] at onDomain
    exact (OpenTuring.SetTheory.Arithmetic.functionOn_iff graph sample).mp onDomain
  have onto : SetTheory.range graph = height := by
    apply mem_ext_iff.mpr
    intro y
    rw [mem_range_iff]
    exact (exists_congr fun x => (atRead x y).symm).trans
      ((witness.onto y).symm.trans (membership y height))
  have injection : Injective graph := by
    intro first second target firstEdge secondEdge
    have firstAt := (atRead first target).mpr firstEdge
    have secondAt := (atRead second target).mpr secondEdge
    have firstIn := SetRecursion.at_domain witness.functionOn firstAt
    have secondIn := SetRecursion.at_domain witness.functionOn secondAt
    rcases N.ordinal_compare (ordinals first firstIn) (ordinals second secondIn) with before | equal | after
    · exact (mem_irrefl target ((membership target target).mp
        ((witness.order first second target target firstAt secondAt).mp before))).elim
    · exact equal
    · exact (mem_irrefl target ((membership target target).mp
        ((witness.order second first target target secondAt firstAt).mp after))).elim
  exact ⟨reverseGraph graph, by simpa only [function.2, onto] using reverseGraph_function injection,
    reverseGraph_injective function.1⟩

theorem LongHostedSamples.exists_outside_finite
    (membership : ∀ x y : V, N.mem x y ↔ x ∈ y)
    {host : A} {set bad : V} (samples : N.LongHostedSamples host (ω : V) set)
    (ordinals : ∀ x, N.mem x set → OpenTuring.SetTheory.Membership.Ordinal N.mem x)
    (finite : InternallyFinite bad) : ∃ marker, N.mem marker set ∧ marker ∉ bad := by
  classical
  by_contra none
  have included : set ⊆ bad := by
    intro marker member
    by_contra absent
    exact none ⟨marker, (membership marker set).mpr member, absent⟩
  obtain ⟨bound, natural, small⟩ := finite
  obtain ⟨sample, _, subset, graph, _, witness⟩ := samples (SetTheory.succ bound)
    ((membership _ _).mpr (ω_succ_closed natural))
  have large := witness.height_cardLE N membership (fun x member => ordinals x (subset x member))
  have sampleIn : sample ⊆ set := fun x member =>
    (membership x set).mp (subset x ((membership x sample).mpr member))
  exact successor_not_cardLE_nat bound natural
    (large.trans ((cardLE_of_subset sampleIn).trans ((cardLE_of_subset included).trans small)))

theorem LongHostedSamples.constant_membership_false
    (membership : ∀ x y : V, N.mem x y ↔ x ∈ y)
    {host : A} {set bad : V} (samples : N.LongHostedSamples host (ω : V) set)
    (ordinals : ∀ x, N.mem x set → OpenTuring.SetTheory.Membership.Ordinal N.mem x)
    (finite : InternallyFinite bad)
    (constant : ∀ first second, N.mem first set → N.mem second set → (first ∈ bad ↔ second ∈ bad)) :
    ∀ marker, N.mem marker set → marker ∉ bad := by
  obtain ⟨outside, outsideIn, absent⟩ := samples.exists_outside_finite N membership ordinals finite
  intro marker member present
  exact absent ((constant marker outside member outsideIn).mp present)

theorem PreparationWitness.marker_exists_outside_finite
    (membership : ∀ x y : V, N.mem x y ↔ x ∈ y)
    {host q : A} {n palette delta f table first second dividing bad : V}
    (prepared : N.PreparationWitness host q (ω : V) n palette delta f table first second dividing)
    (finite : InternallyFinite bad) :
    ∃ marker, N.mem marker first ∧ N.mem marker dividing ∧ marker ∉ bad := by
  obtain ⟨marker, inside, absent⟩ := prepared.2.2.2.1.exists_outside_finite N membership
    (fun x member => (prepared.2.1 x ((N.mem_inter first dividing x).mp member).1).1) finite
  exact ⟨marker, ((N.mem_inter first dividing marker).mp inside).1,
    ((N.mem_inter first dividing marker).mp inside).2, absent⟩

theorem PreparationWitness.marker_membership_false
    (membership : ∀ x y : V, N.mem x y ↔ x ∈ y)
    {host q : A} {n palette delta f table first second dividing bad : V}
    (prepared : N.PreparationWitness host q (ω : V) n palette delta f table first second dividing)
    (finite : InternallyFinite bad)
    (constant : ∀ x y, N.mem x first → N.mem x dividing → N.mem y first → N.mem y dividing →
      (x ∈ bad ↔ y ∈ bad)) :
    ∀ marker, N.mem marker first → N.mem marker dividing → marker ∉ bad := by
  obtain ⟨outside, outsideFirst, outsideBelow, absent⟩ := prepared.marker_exists_outside_finite N membership finite
  intro marker firstIn below present
  exact absent ((constant marker outside firstIn below outsideFirst outsideBelow).mp present)

end OpenTuring.SquareRepresentation.SquareContext
