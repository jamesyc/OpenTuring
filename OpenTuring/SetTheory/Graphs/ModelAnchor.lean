module
public import OpenTuring.SetTheory.Graphs.ModelOrder
public import OpenTuring.SetTheory.Order.ModelHartogs

/-! A Hartogs anchor with repeated blocks. Repetition replaces the usual
initial-cardinal tail argument; every tail contains a whole later block. -/

@[expose] public section
namespace OpenTuring.SetTheory.Graph
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

noncomputable def blockBase (h : V) : V := (ω : V) ×ˢ h
noncomputable def blockDomain (h : V) : V := insert (blockBase h) (blockBase h)

/-- The exact interface of a repeated ordinal anchor in a larger graph.
`embed` permits a disjoint tagged copy while keeping the original vertices
of the structure being encoded literal. -/
structure RepeatedAnchor (h U G : V) (embed : V → V) (edge : V → V → Prop) : Prop where
  ordinal : IsOrdinal h
  inhabited : IsNonempty h
  bound : ¬h ≤# ℘ U
  definable : ℒₛₑₜ-function₁ embed
  cover : ∀ x, x ∈ G ↔ (∃ p ∈ blockDomain h, x = embed p) ∨ x ∈ U
  edges : ∀ p ∈ blockDomain h, ∀ q ∈ blockDomain h,
    edge (embed p) (embed q) ↔ TopLt (blockBase h) (blockBase h) BlockLt p q
  noEntry : ∀ x ∈ U, ∀ p ∈ blockDomain h, ¬edge x (embed p)
  noExit : ∀ p ∈ blockBase h, ∀ x ∈ U, ¬edge (embed p) x
  loopless : ∀ x, ¬edge x x

namespace RepeatedAnchor

variable {h U G : V} {embed : V → V} {edge : V → V → Prop}
    (a : RepeatedAnchor h U G embed edge) {R : V}
    (map : OpenTuring.Graph.TotalStrongMultimap (fun x : V => x ∈ G) edge
      (fun x y => ⟨x,y⟩ₖ ∈ R))

theorem base_in_domain {p : V} (hp : p ∈ blockBase h) : p ∈ blockDomain h :=
  mem_insert.mpr (.inr hp)

theorem top_in_domain : blockBase h ∈ blockDomain h := mem_insert.mpr (.inl rfl)

include a

theorem point_mem {p : V} (hp : p ∈ blockDomain h) : embed p ∈ G :=
  (a.cover _).mpr (.inl ⟨p, hp, rfl⟩)

theorem base_edge {p q : V} (hp : p ∈ blockBase h) (hq : q ∈ blockBase h)
    (less : BlockLt p q) : edge (embed p) (embed q) :=
  (a.edges p (base_in_domain hp) q (base_in_domain hq)).mpr ⟨hp, .inr ⟨hq, less⟩⟩

theorem top_edge {p : V} (hp : p ∈ blockBase h) : edge (embed p) (embed (blockBase h)) :=
  (a.edges p (base_in_domain hp) _ top_in_domain).mpr ⟨hp, .inl rfl⟩

include map

/-- An image of a lower anchor vertex cannot escape. Otherwise the fibers
of the next whole block inject the Hartogs bound into the power set of U. -/
theorem lower_closed {p y : V} (hp : p ∈ blockBase h) (hpy : ⟨embed p,y⟩ₖ ∈ R) :
    ∃ q ∈ blockDomain h, y = embed q := by
  rcases (a.cover y).mp (map.supported hpy).2 with inside | outside
  · exact inside
  · exfalso
    apply a.bound
    obtain ⟨n, hn, x, hx, rfl⟩ := mem_prod_iff.mp hp
    let next (z : V) := embed ⟨succ n,z⟩ₖ
    have embDef := a.definable
    have nextDef : ℒₛₑₜ-function₁ next := by unfold next; definability
    have readsDef : ℒₛₑₜ-relation (fun z v : V => ⟨next z,v⟩ₖ ∈ R) := by definability
    have nextIn (z : V) (hz : z ∈ h) : ⟨succ n,z⟩ₖ ∈ blockBase h :=
      kpair_mem_iff.mpr ⟨ω_succ_closed hn, hz⟩
    have after (z : V) (hz : z ∈ h) : edge (embed ⟨n,x⟩ₖ) (next z) :=
      a.base_edge (kpair_mem_iff.mpr ⟨hn,hx⟩) (nextIn z hz)
        ((blockLt_pair n x (succ n) z).mpr (.inl (mem_succ_self n)))
    apply cardLE_power_of_definable_fibers (D := h) (U := U) readsDef
    · intro z hz
      obtain ⟨v, hv⟩ := map.total (next z) (a.point_mem (base_in_domain (nextIn z hz)))
      refine ⟨v, ?_, hv⟩
      rcases (a.cover v).mp (map.supported hv).2 with ⟨q, hq, rfl⟩ | inU
      · exact (a.noEntry y outside q hq (map.preserves (after z hz) hpy hv)).elim
      · exact inU
    · intro z hz w hw v _ hzv hwv
      rcases a.ordinal.trichotomy z hz w hw with before | same | after
      · exact (a.loopless v (map.preserves
          (a.base_edge (nextIn z hz) (nextIn w hw)
            ((blockLt_pair _ _ _ _).mpr (.inr ⟨rfl, before⟩))) hzv hwv)).elim
      · exact same
      · exact (a.loopless v (map.preserves
          (a.base_edge (nextIn w hw) (nextIn z hz)
            ((blockLt_pair _ _ _ _).mpr (.inr ⟨rfl, after⟩))) hwv hzv)).elim

theorem top_closed {y : V} (hy : ⟨embed (blockBase h),y⟩ₖ ∈ R) :
    ∃ q ∈ blockDomain h, y = embed q := by
  obtain ⟨i, hi⟩ := a.inhabited.nonempty
  have p0 : ⟨(0 : V),i⟩ₖ ∈ blockBase h := kpair_mem_iff.mpr ⟨zero_mem_ω, hi⟩
  have p1 : ⟨(1 : V),i⟩ₖ ∈ blockBase h := kpair_mem_iff.mpr ⟨one_mem_ω, hi⟩
  obtain ⟨u, hu⟩ := map.total (embed ⟨0,i⟩ₖ) (a.point_mem (base_in_domain p0))
  obtain ⟨v, hv⟩ := map.total (embed ⟨1,i⟩ₖ) (a.point_mem (base_in_domain p1))
  obtain ⟨r, hr, rfl⟩ := a.lower_closed map p0 hu
  obtain ⟨s, hs, rfl⟩ := a.lower_closed map p1 hv
  have less : TopLt (blockBase h) (blockBase h) BlockLt r s :=
    (a.edges r hr s hs).mp (map.preserves
      (a.base_edge p0 p1 ((blockLt_pair _ _ _ _).mpr (.inl zero_mem_one))) hu hv)
  rcases (a.cover y).mp (map.supported hy).2 with inside | outside
  · exact inside
  · exact (a.noExit r less.1 y outside (map.preserves (a.top_edge p0) hu hy)).elim

/-- The top anchor has exactly its own singleton fiber. The proof uses
internal well-foundedness of the lexicographic product, not external
well-foundedness of the model's ordinals or natural numbers. -/
theorem top_fixed (y : V) :
    ⟨embed (blockBase h),y⟩ₖ ∈ R ↔ y = embed (blockBase h) := by
  have embDef := a.definable
  let A := blockDomain h
  let S (p q : V) := p ∈ A ∧ q ∈ A ∧ ⟨embed p,embed q⟩ₖ ∈ R
  let L := TopLt (blockBase h) (blockBase h) BlockLt
  have sDef : ℒₛₑₜ-relation S := by unfold S; definability
  have lDef : ℒₛₑₜ-relation L := by unfold L TopLt BlockLt; definability
  have total (p : V) (hp : p ∈ A) : ∃ q ∈ A, S p q := by
    obtain ⟨v, hv⟩ := map.total (embed p) (a.point_mem hp)
    have found : ∃ q ∈ A, v = embed q := by
      rcases mem_insert.mp hp with rfl | before
      · exact a.top_closed map hv
      · exact a.lower_closed map before hv
    obtain ⟨q, hq, rfl⟩ := found
    exact ⟨q, hq, hp, hq, hv⟩
  have preserves (x z u v : V) (lxz : L x z) (hxu : S x u) (hzv : S z v) : L u v :=
    (a.edges u hxu.2.1 v hzv.2.1).mp (map.preserves
      ((a.edges x hxu.1 z hzv.1).mpr lxz) hxu.2.2 hzv.2.2)
  have fixed (y : V) (hy : ⟨embed (blockBase h),y⟩ₖ ∈ R) : y = embed (blockBase h) := by
    obtain ⟨q, hq, rfl⟩ := a.top_closed map hy
    have noDecrease := multimap_not_decreasing sDef lDef
      (topLt_wellFounded (mem_irrefl _) (blockLt_wellFounded (ω : V) h))
      total preserves top_in_domain hq ⟨top_in_domain, hq, hy⟩
    rcases mem_insert.mp hq with rfl | before
    · rfl
    · exact (noDecrease ⟨before, .inl rfl⟩).elim
  refine ⟨fixed y, fun same => ?_⟩
  obtain ⟨v, hv⟩ := map.total (embed (blockBase h)) (a.point_mem top_in_domain)
  exact ((fixed v hv).trans same.symm) ▸ hv

end RepeatedAnchor
end OpenTuring.SetTheory.Graph
