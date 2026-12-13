module
public import OpenTuring.Theory.I0.Iteration.Choice.ChoiceForcingRankGroundClosure
public import OpenTuring.SetTheory.Forcing.Rank.ValueMapsGeneric

public section

open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory
namespace OpenTuring.SetTheory.MembershipEndEmbedding
open OpenTuring.Theory.I0.Iteration
open OpenTuring.SetTheory.Forcing
open OpenTuring.SetTheory (MembershipEndEmbedding)
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

attribute [local instance] OpenTuring.Theory.I0.Iteration.stageSetStructure
variable {V W : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable [SetStructure W] [Nonempty W] [W↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- A generic over the smaller model meets all dense sets of the larger
model when every subset of the forcing is represented in the smaller
one. No definition of the entire smaller model is needed. -/
def extendGeneric (j : MembershipEndEmbedding V W) {Q o : V}
    (subsets : ∀ d ⊆ j.toEmbedding Q, ∃ a : V, j.toEmbedding a = d)
    (G : GroundGeneric Q (Refines o)) : GroundGeneric (j.toEmbedding Q) (Refines (j.toEmbedding o)) where
  holds p := ∃ t, G.holds t ∧ p = j.toEmbedding t
  condition p := by
    rintro ⟨t,ht,rfl⟩
    exact (j.mem_iff _ _).mpr (G.condition _ ht)
  inhabited := by
    obtain ⟨p,hp⟩ := G.inhabited
    exact ⟨_,p,hp,rfl⟩
  weakens := by
    rintro p q ⟨a,ha,rfl⟩ hq ext
    obtain ⟨b,hb,rfl⟩ := (j.mem_image_iff q Q).mp hq
    exact ⟨b,G.weakens ha hb ((j.edge_iff o a b).mp ext),rfl⟩
  directed := by
    rintro p q ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩
    obtain ⟨r,hr,ra,rb⟩ := G.directed ha hb
    exact ⟨_,⟨r,hr,rfl⟩,(j.edge_iff _ _ _).mpr ra,(j.edge_iff _ _ _).mpr rb⟩
  meets := by
    intro d small dense
    obtain ⟨a,rfl⟩ := subsets d small
    have sub : a ⊆ Q := fun x hx => (j.mem_iff _ _).mp (small _ ((j.mem_iff _ _).mpr hx))
    obtain ⟨p,pa,hp⟩ := G.meets a sub (fun x hx => by
      obtain ⟨r,hr,rx⟩ := dense _ ((j.mem_iff _ _).mpr hx)
      obtain ⟨b,hb,rfl⟩ := (j.mem_image_iff r a).mp hr
      exact ⟨b,hb,(j.edge_iff _ _ _).mp rx⟩)
    exact ⟨_,(j.mem_iff _ _).mpr pa,p,hp,rfl⟩

theorem extendGeneric_holds (j : MembershipEndEmbedding V W) {Q o : V}
    (subsets : ∀ d ⊆ j.toEmbedding Q, ∃ a : V, j.toEmbedding a = d)
    (G : GroundGeneric Q (Refines o)) (p : W) :
    (j.extendGeneric subsets G).holds p ↔ ∃ t, G.holds t ∧ p = j.toEmbedding t := Iff.rfl

/-- Pull an outer generic back to the smaller model on the same forcing. -/
def restrictGeneric (j : MembershipEndEmbedding V W) {Q o : V}
    (G : GroundGeneric (j.toEmbedding Q) (Refines (j.toEmbedding o))) : GroundGeneric Q (Refines o) where
  holds p := G.holds (j.toEmbedding p)
  condition p hp := (j.mem_iff _ _).mp (G.condition _ hp)
  inhabited := by
    obtain ⟨p,hp⟩ := G.inhabited
    obtain ⟨q,_,rfl⟩ := (j.mem_image_iff p Q).mp (G.condition p hp)
    exact ⟨q,hp⟩
  weakens := fun hp hq pq => G.weakens hp ((j.mem_iff _ _).mpr hq) ((j.edge_iff _ _ _).mpr pq)
  directed := by
    intro p q hp hq
    obtain ⟨r,hr,rp,rq⟩ := G.directed hp hq
    obtain ⟨u,_,rfl⟩ := (j.mem_image_iff r Q).mp (G.condition r hr)
    exact ⟨u,hr,(j.edge_iff _ _ _).mp rp,(j.edge_iff _ _ _).mp rq⟩
  meets := by
    intro d sub dense
    have ds : j.toEmbedding d ⊆ j.toEmbedding Q := j.map_subset sub
    obtain ⟨p,pd,gp⟩ := G.meets (j.toEmbedding d) ds (fun p hp => by
      obtain ⟨q,hq,rfl⟩ := (j.mem_image_iff p Q).mp hp
      obtain ⟨r,hr,rq⟩ := dense q hq
      exact ⟨j.toEmbedding r,(j.mem_iff _ _).mpr hr,(j.edge_iff _ _ _).mpr rq⟩)
    obtain ⟨q,hq,rfl⟩ := (j.mem_image_iff p d).mp pd
    exact ⟨q,hq,gp⟩

theorem restrictGeneric_holds (j : MembershipEndEmbedding V W) {Q o : V}
    (G : GroundGeneric (j.toEmbedding Q) (Refines (j.toEmbedding o))) (p : V) :
    (j.restrictGeneric G).holds p ↔ G.holds (j.toEmbedding p) := Iff.rfl

theorem extendGeneric_restrictGeneric (j : MembershipEndEmbedding V W) {Q o : V}
    (subsets : ∀ d ⊆ j.toEmbedding Q, ∃ a : V, j.toEmbedding a = d)
    (G : GroundGeneric (j.toEmbedding Q) (Refines (j.toEmbedding o))) :
    j.extendGeneric subsets (j.restrictGeneric G) = G := by
  have holds : (j.extendGeneric subsets (j.restrictGeneric G)).holds = G.holds := by
    funext p
    apply propext
    rw [extendGeneric_holds]
    constructor
    · rintro ⟨q,hq,rfl⟩
      exact hq
    · intro hp
      obtain ⟨q,_,rfl⟩ := (j.mem_image_iff p Q).mp (G.condition p hp)
      exact ⟨q,hp,rfl⟩
  generalize E : j.extendGeneric subsets (j.restrictGeneric G) = H at holds ⊢
  cases H
  cases G
  cases holds
  rfl

theorem restrictGeneric_extendGeneric (j : MembershipEndEmbedding V W) {Q o : V}
    (subsets : ∀ d ⊆ j.toEmbedding Q, ∃ a : V, j.toEmbedding a = d)
    (G : GroundGeneric Q (Refines o)) :
    j.restrictGeneric (j.extendGeneric subsets G) = G := by
  have holds : (j.restrictGeneric (j.extendGeneric subsets G)).holds = G.holds := by
    funext p
    apply propext
    change (j.extendGeneric subsets G).holds (j.toEmbedding p) ↔ G.holds p
    rw [extendGeneric_holds]
    exact ⟨fun ⟨q,hq,same⟩ => (j.toEmbedding.injective same).symm ▸ hq,fun hp => ⟨p,hp,rfl⟩⟩
  generalize E : j.restrictGeneric (j.extendGeneric subsets G) = H at holds ⊢
  cases H
  cases G
  cases holds
  rfl

/-- The inclusion of a transitive rank into the ground. Every subset
of an element of that rank is itself in the rank. -/
@[expose] def rankInclusion (height : Ordinal V) : MembershipEndEmbedding (RankGround.Points height) V := by
  exact { toFun := Subtype.val
          inj' := Subtype.val_injective
          mem_image := fun y x => ⟨fun h => ⟨⟨y,(OpenTuring.SetTheory.Rank.level_transitive height).transitive _ x.property _ h⟩,h,rfl⟩,
            fun ⟨_,h,eq⟩ => eq.symm ▸ h⟩ }

theorem rankInclusion_subsets (height : Ordinal V) (Q : RankGround.Points height) :
    ∀ d ⊆ (rankInclusion height).toEmbedding Q, ∃ a, (rankInclusion height).toEmbedding a = d :=
  fun d sub => ⟨⟨d,RankGround.subset_small height Q.property sub⟩,rfl⟩

end OpenTuring.SetTheory.MembershipEndEmbedding
