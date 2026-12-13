module
public import OpenTuring.Theory.I0.Iteration.Choice.ChoiceForcingRankGeneric
public import OpenTuring.Theory.I0.Iteration.Forcing.Rank.IterationOrder

public section

open OpenTuring.OmegaInterpretation
namespace OpenTuring.SetTheory.MembershipEndEmbedding
open OpenTuring.Theory.I0.Iteration
open OpenTuring.SetTheory.Forcing
open OpenTuring.SetTheory (MembershipEndEmbedding)
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
variable {V W M : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable [SetStructure W] [Nonempty W] [W↓[ℒₛₑₜ] ⊧* 𝗭𝗙] [SetStructure M]

def composeEnd (a : MembershipEndEmbedding V W) (b : MembershipEndEmbedding W M) : MembershipEndEmbedding V M where
  toFun x := b.toEmbedding (a.toEmbedding x)
  inj' := b.toEmbedding.injective.comp a.toEmbedding.injective
  mem_image y x := by
    rw [b.mem_image_iff]
    constructor
    · rintro ⟨w,hw,rfl⟩
      obtain ⟨v,hv,rfl⟩ := (a.mem_image_iff w x).mp hw
      exact ⟨v,hv,rfl⟩
    · rintro ⟨v,hv,rfl⟩
      exact ⟨_,(a.mem_iff _ _).mpr hv,rfl⟩

theorem map_order_laws (e : MembershipEndEmbedding V W) {Q o one : V} (laws : Iteration.OrderLaws Q o one) :
    Iteration.OrderLaws (e.toEmbedding Q) (e.toEmbedding o) (e.toEmbedding one) := by
  refine ⟨?_,?_,(e.mem_iff _ _).mpr laws.2.2.1,?_⟩
  · intro p hp
    obtain ⟨a,ha,rfl⟩ := (e.mem_image_iff _ _).mp hp
    exact (e.edge_iff _ _ _).mpr (laws.1 a ha)
  · intro p hp q hq r hr pq qr
    obtain ⟨a,ha,rfl⟩ := (e.mem_image_iff _ _).mp hp
    obtain ⟨b,hb,rfl⟩ := (e.mem_image_iff _ _).mp hq
    obtain ⟨c,hc,rfl⟩ := (e.mem_image_iff _ _).mp hr
    exact (e.edge_iff _ _ _).mpr (laws.2.1 a ha b hb c hc ((e.edge_iff _ _ _).mp pq) ((e.edge_iff _ _ _).mp qr))
  · intro p hp
    obtain ⟨a,ha,rfl⟩ := (e.mem_image_iff _ _).mp hp
    exact (e.edge_iff _ _ _).mpr (laws.2.2.2 a ha)

/-- With the same generic on the common poset the membership inclusion
lifts to the two generic quotients. Every checked ground parameter and
every evaluation of a smaller name has its expected image. -/
theorem extendGeneric_embedding (e : MembershipEndEmbedding V W) {Q o one : V}
    (subsets : ∀ d ⊆ e.toEmbedding Q, ∃ a : V, e.toEmbedding a = d) (laws : Iteration.OrderLaws Q o one)
    (G : GroundGeneric Q (Refines o)) :
    let H := e.extendGeneric subsets G
    let big := e.map_order_laws laws
    ∃ L : MembershipEndEmbedding (GenericExtension laws.2.1 G laws.1) (GenericExtension big.2.1 H big.1),
      (∀ a : V, L.toEmbedding ((genericNameModel laws.2.1 G laws.1).val a) =
        (genericNameModel big.2.1 H big.1).val (e.toEmbedding a)) ∧
      ∀ a : V, L.toEmbedding (check laws.2.1 G laws.1 one a) = check big.2.1 H big.1 (e.toEmbedding one) (e.toEmbedding a) := by
  let H := e.extendGeneric subsets G
  let big := e.map_order_laws laws
  letI := generic_extension_zf big.2.1 H big.1 big.2.2.1 big.2.2.2
  let c := checkEmbedding big.2.1 H big.1 big.2.2.1 big.2.2.2
  let k := e.composeEnd c
  obtain ⟨F,full⟩ := generic_filter_set big.2.1 H big.1 (e.toEmbedding one)
  have filter (z : GenericExtension big.2.1 H big.1) : z ∈ F ↔ ∃ p, G.holds p ∧ z = k.toEmbedding p := by
    rw [full]
    constructor
    · rintro ⟨w,hw,rfl⟩
      obtain ⟨p,hp,rfl⟩ := (e.extendGeneric_holds subsets G w).mp hw
      exact ⟨p,hp,rfl⟩
    · rintro ⟨p,hp,rfl⟩
      exact ⟨_,(e.extendGeneric_holds subsets G _).mpr ⟨p,hp,rfl⟩,rfl⟩
  refine ⟨intermediateEmbedding laws.2.1 G laws.1 k filter,fun a => ?_,
    intermediateEmbedding_check laws.2.1 G laws.1 laws.2.2.1 laws.2.2.2 k filter⟩
  exact (intermediateEmbedding_mk laws.2.1 G laws.1 k filter a).trans
    (nameValue_generic big.2.1 H big.1 big.2.2.1 big.2.2.2 full (e.toEmbedding a))

end OpenTuring.SetTheory.MembershipEndEmbedding
