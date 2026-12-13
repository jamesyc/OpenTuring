module
public import OpenTuring.SetTheory.Graphs.ModelMultimap
public import Foundation.FirstOrder.SetTheory.Ordinal

/-! Wellordered graph components, using only model-internal minimization. -/

@[expose] public section
namespace OpenTuring.SetTheory.Graph
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- A definable total order-preserving relation on an internally well-founded
set cannot move a point downwards. No function is selected from its fibers. -/
theorem multimap_not_decreasing {D : V} {R L : V → V → Prop}
    (rDef : ℒₛₑₜ-relation R) (lDef : ℒₛₑₜ-relation L)
    (wellFounded : IsWellFoundedRel (fun x : V => x ∈ D) L)
    (total : ∀ x ∈ D, ∃ y ∈ D, R x y)
    (preserves : ∀ x y u v, L x y → R x u → R y v → L u v)
    {x y : V} (hx : x ∈ D) (hy : y ∈ D) (hxy : R x y) : ¬L y x := by
  intro lower
  let bad := {z ∈ D ; ∃ u ∈ D, R z u ∧ L u z}
  have inBad (z : V) : z ∈ bad ↔ z ∈ D ∧ ∃ u ∈ D, R z u ∧ L u z := by
    simp [bad]
  obtain ⟨a, ha, least⟩ := wellFounded.wf bad
    (fun z hz => ((inBad z).mp hz).1) ⟨x, (inBad x).mpr ⟨hx, y, hy, hxy, lower⟩⟩
  obtain ⟨_, b, hb, hab, below⟩ := (inBad a).mp ha
  obtain ⟨c, hc, hbc⟩ := total b hb
  exact least b ((inBad b).mpr ⟨hb, c, hc, hbc, preserves b a c b below hbc hab⟩) below

/-- Lexicographic membership on ordered pairs. -/
def BlockLt (p q : V) : Prop :=
  kpair.π₁ p ∈ kpair.π₁ q ∨
    (kpair.π₁ p = kpair.π₁ q ∧ kpair.π₂ p ∈ kpair.π₂ q)

@[simp] theorem blockLt_pair (n x m y : V) :
    BlockLt ⟨n,x⟩ₖ ⟨m,y⟩ₖ ↔ n ∈ m ∨ (n = m ∧ x ∈ y) := by
  simp [BlockLt]

theorem blockLt_definable : ℒₛₑₜ-relation[V] BlockLt := by
  unfold BlockLt
  definability

theorem blockLt_loopless (p : V) : ¬BlockLt p p := by
  simp [BlockLt]

/-- The lexicographic product is internally well founded even when the
ambient membership relation is externally ill founded. -/
theorem blockLt_wellFounded (X Y : V) :
    IsWellFoundedRel (fun p : V => p ∈ X ×ˢ Y) BlockLt := by
  constructor
  intro S supported nonempty
  obtain ⟨p, hp⟩ := nonempty.nonempty
  obtain ⟨n, hn, x, hx, rfl⟩ := mem_prod_iff.mp (supported p hp)
  have domainInhabited : IsNonempty (domain S) :=
    ⟨n, mem_domain_iff.mpr ⟨x, hp⟩⟩
  obtain ⟨m, hm, leastFirst⟩ := @foundation V _ _ _ (domain S) domainInhabited
  obtain ⟨u, hmu⟩ := mem_domain_iff.mp hm
  have hu : u ∈ Y := (kpair_mem_iff.mp (supported _ hmu)).2
  have fiberInhabited : IsNonempty (fiber S Y m) :=
    ⟨u, (mem_fiber S Y m u).mpr ⟨hu, hmu⟩⟩
  obtain ⟨v, hv, leastSecond⟩ := @foundation V _ _ _ (fiber S Y m) fiberInhabited
  have hmv := (mem_fiber S Y m v).mp hv |>.2
  refine ⟨⟨m,v⟩ₖ, hmv, fun q hq order => ?_⟩
  obtain ⟨k, hk, z, hz, rfl⟩ := mem_prod_iff.mp (supported q hq)
  rcases (blockLt_pair k z m v).mp order with first | ⟨rfl, second⟩
  · exact leastFirst k (mem_domain_iff.mpr ⟨z, hq⟩) first
  · exact leastSecond z ((mem_fiber S Y k z).mpr ⟨hz, hq⟩) second

theorem blockLt_compare {X Y p q : V} (hX : IsOrdinal X) (hY : IsOrdinal Y)
    (hp : p ∈ X ×ˢ Y) (hq : q ∈ X ×ˢ Y) :
    BlockLt p q ∨ p = q ∨ BlockLt q p := by
  obtain ⟨n, hn, x, hx, rfl⟩ := mem_prod_iff.mp hp
  obtain ⟨m, hm, y, hy, rfl⟩ := mem_prod_iff.mp hq
  rcases hX.trichotomy n hn m hm with first | rfl | last
  · exact .inl ((blockLt_pair _ _ _ _).mpr (.inl first))
  · rcases hY.trichotomy x hx y hy with first | rfl | last
    · exact .inl ((blockLt_pair _ _ _ _).mpr (.inr ⟨rfl, first⟩))
    · exact .inr (.inl rfl)
    · exact .inr (.inr ((blockLt_pair _ _ _ _).mpr (.inr ⟨rfl, last⟩)))
  · exact .inr (.inr ((blockLt_pair _ _ _ _).mpr (.inl last)))

/-- Add a new greatest point to a set relation. -/
def TopLt (D top : V) (L : V → V → Prop) (x y : V) : Prop :=
  x ∈ D ∧ (y = top ∨ (y ∈ D ∧ L x y))

theorem topLt_wellFounded {D top : V} {L : V → V → Prop}
    (fresh : top ∉ D)
    (wellFounded : IsWellFoundedRel (fun x : V => x ∈ D) L) :
    IsWellFoundedRel (fun x : V => x ∈ insert top D) (TopLt D top L) := by
  constructor
  intro S supported nonempty
  by_cases earlier : IsNonempty (S ∩ D)
  · obtain ⟨x, hx, least⟩ := wellFounded.wf (S ∩ D)
      (fun z hz => (mem_inter_iff.mp hz).2) earlier
    refine ⟨x, (mem_inter_iff.mp hx).1, fun y hy order => ?_⟩
    rcases order.2 with rfl | ⟨_, less⟩
    · exact fresh (mem_inter_iff.mp hx).2
    · exact least y (mem_inter_iff.mpr ⟨hy, order.1⟩) less
  · obtain ⟨x, hx⟩ := nonempty.nonempty
    refine ⟨x, hx, fun y hy order => ?_⟩
    exact earlier ⟨y, mem_inter_iff.mpr ⟨hy, order.1⟩⟩

end OpenTuring.SetTheory.Graph
