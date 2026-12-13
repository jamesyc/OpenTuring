module
public import OpenTuring.SetTheory.Rank.FoundationCollection

@[expose] public section
namespace OpenTuring.SetTheory.Collapse
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Rank
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Each nonempty subset of the domain *in the set model* has a minimal
element. This applies to models with externally ill-founded membership. -/
def InternallyWellFounded (W : V) (R : V → V → Prop) : Prop :=
  ∀ A, A ⊆ W → IsNonempty A → ∃ x ∈ A, ∀ p ∈ A, ¬R p x

/-- A partial collapse, defined on a predecessor-closed part of the
domain. Its graph and every image set belong to the ambient model. -/
structure Attempt (W : V) (R : V → V → Prop) (g : V) : Prop where
  function : IsFunction g
  bounded : domain g ⊆ W
  lower : ∀ x ∈ domain g, ∀ p ∈ W, R p x → p ∈ domain g
  equation : ∀ x y, (⟨x, y⟩ₖ : V) ∈ g → ∀ z, z ∈ y ↔ ∃ p ∈ W, R p x ∧ (⟨p, z⟩ₖ : V) ∈ g

private theorem attempt_definable (W : V) (R : V → V → Prop) (defined : ℒₛₑₜ-relation[V] R) :
    ℒₛₑₜ-predicate[V] (Attempt W R) := by
  let spec (g : V) := IsFunction g ∧ domain g ⊆ W ∧
    (∀ x ∈ domain g, ∀ p ∈ W, R p x → p ∈ domain g) ∧
    (∀ x y, (⟨x, y⟩ₖ : V) ∈ g → ∀ z, z ∈ y ↔ ∃ p ∈ W, R p x ∧ (⟨p, z⟩ₖ : V) ∈ g)
  have checked : ℒₛₑₜ-predicate[V] spec := by unfold spec; definability
  exact checked.of_iff fun v => ⟨fun h => ⟨h.function, h.bounded, h.lower, h.equation⟩,
    fun ⟨f, b, l, e⟩ => ⟨f, b, l, e⟩⟩

theorem Attempt.agree {W : V} {R : V → V → Prop} (wf : InternallyWellFounded W R) {g h : V}
    (first : Attempt W R g) (second : Attempt W R h) {x y z : V}
    (atY : (⟨x, y⟩ₖ : V) ∈ g) (atZ : (⟨x, z⟩ₖ : V) ∈ h) : y = z := by
  by_contra different
  let mismatch (a : V) := ∃ b c, (⟨a, b⟩ₖ : V) ∈ g ∧ (⟨a, c⟩ₖ : V) ∈ h ∧ b ≠ c
  let bad := sep W mismatch (by unfold mismatch; definability)
  have recorded (a : V) : a ∈ bad ↔ a ∈ W ∧ mismatch a := by simp only [bad, mem_sep_iff]
  have inBad : x ∈ bad := (recorded x).mpr ⟨first.bounded _ (mem_domain_of_kpair_mem atY), y, z, atY, atZ, different⟩
  obtain ⟨a, smallest, minimal⟩ := wf bad (fun p hp => ((recorded p).mp hp).1) ⟨x, inBad⟩
  obtain ⟨_, b, c, left, right, clash⟩ := (recorded a).mp smallest
  have lower (p : V) (hp : p ∈ W) (before : R p a) {u w : V}
      (firstAt : (⟨p, u⟩ₖ : V) ∈ g) (secondAt : (⟨p, w⟩ₖ : V) ∈ h) : u = w := by
    by_contra ne
    exact minimal p ((recorded p).mpr ⟨hp, u, w, firstAt, secondAt, ne⟩) before
  apply clash
  apply mem_ext_iff.mpr
  intro t
  constructor
  · intro member
    obtain ⟨p, hp, before, tAt⟩ := (first.equation a b left t).mp member
    obtain ⟨s, sAt⟩ := mem_domain_iff.mp (second.lower a (mem_domain_of_kpair_mem right) p hp before)
    exact (second.equation a c right t).mpr ⟨p, hp, before, (lower p hp before tAt sAt).symm ▸ sAt⟩
  · intro member
    obtain ⟨p, hp, before, tAt⟩ := (second.equation a c right t).mp member
    obtain ⟨s, sAt⟩ := mem_domain_iff.mp (first.lower a (mem_domain_of_kpair_mem left) p hp before)
    exact (first.equation a b left t).mpr ⟨p, hp, before, lower p hp before sAt tAt ▸ sAt⟩

theorem Attempt.union {W : V} {R : V → V → Prop} (wf : InternallyWellFounded W R) (graphs : V)
    (valid : ∀ g ∈ graphs, Attempt W R g) : Attempt W R (⋃ˢ graphs) := by
  let G := ⋃ˢ graphs
  have function : IsFunction G := by
    apply isFunction_iff.mpr
    apply mem_function.intro
    · intro p hp
      obtain ⟨g, stored, member⟩ := mem_sUnion_iff.mp hp
      obtain ⟨a, b, rfl⟩ := IsFunction.mem_eq_kpair (hf := (valid g stored).function) member
      exact mem_prod_iff.mpr ⟨a, mem_domain_of_kpair_mem hp, b, mem_range_of_kpair_mem hp, rfl⟩
    · intro x inside
      obtain ⟨y, entry⟩ := mem_domain_iff.mp inside
      obtain ⟨g, held, atY⟩ := mem_sUnion_iff.mp entry
      refine ⟨y, entry, fun z atZ => ?_⟩
      obtain ⟨h, stored, other⟩ := mem_sUnion_iff.mp atZ
      exact (valid h stored).agree wf (valid g held) other atY
  refine ⟨function, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, entry⟩ := mem_domain_iff.mp hx
    obtain ⟨g, held, atY⟩ := mem_sUnion_iff.mp entry
    exact (valid g held).bounded x (mem_domain_of_kpair_mem atY)
  · intro x hx p hp before
    obtain ⟨y, entry⟩ := mem_domain_iff.mp hx
    obtain ⟨g, held, atY⟩ := mem_sUnion_iff.mp entry
    obtain ⟨z, part⟩ := mem_domain_iff.mp ((valid g held).lower x (mem_domain_of_kpair_mem atY) p hp before)
    exact mem_domain_iff.mpr ⟨z, mem_sUnion_iff.mpr ⟨g, held, part⟩⟩
  · intro x y atY z
    obtain ⟨g, held, entry⟩ := mem_sUnion_iff.mp atY
    have good := valid g held
    constructor
    · intro member
      obtain ⟨p, hp, before, atZ⟩ := (good.equation x y entry z).mp member
      exact ⟨p, hp, before, mem_sUnion_iff.mpr ⟨g, held, atZ⟩⟩
    · rintro ⟨p, hp, before, atZ⟩
      obtain ⟨s, atS⟩ := mem_domain_iff.mp (good.lower x (mem_domain_of_kpair_mem entry) p hp before)
      have all : (⟨p, s⟩ₖ : V) ∈ G := mem_sUnion_iff.mpr ⟨g, held, atS⟩
      have same := IsFunction.unique (hf := function) all atZ
      exact (good.equation x y entry z).mpr ⟨p, hp, before, same ▸ atS⟩

private theorem collect_attempts {W : V} {R : V → V → Prop} (wf : InternallyWellFounded W R)
    (defined : ℒₛₑₜ-relation[V] R) (D : V) (covered : ∀ x ∈ D, ∃ g, Attempt W R g ∧ x ∈ domain g) :
    ∃ g, Attempt W R g ∧ D ⊆ domain g := by
  let witness (x g : V) := Attempt W R g ∧ x ∈ domain g
  have read : ℒₛₑₜ-relation[V] witness := by
    have partials := attempt_definable W R defined
    unfold witness
    definability
  obtain ⟨graphs, enough, all⟩ := collection_global boundedCollection_of_zf witness read D
  refine ⟨⋃ˢ graphs, Attempt.union wf graphs (fun g hg => ?_), fun x hx => ?_⟩
  · obtain ⟨_, h⟩ := all g hg
    exact h.1
  · obtain ⟨candidate, agrees⟩ := covered x hx
    obtain ⟨g, hg, inside⟩ := enough x candidate hx agrees
    obtain ⟨y, pair⟩ := mem_domain_iff.mp hg.2
    exact mem_domain_iff.mpr ⟨y, mem_sUnion_iff.mpr ⟨g, inside, pair⟩⟩

private theorem Attempt.attach {W : V} {R : V → V → Prop} {g x y : V} (attempt : Attempt W R g)
    (inW : x ∈ W) (outside : x ∉ domain g) (covers : ∀ p ∈ W, R p x → p ∈ domain g)
    (image : ∀ z, z ∈ y ↔ ∃ p ∈ W, R p x ∧ (⟨p, z⟩ₖ : V) ∈ g) :
    Attempt W R (insert ⟨x, y⟩ₖ g) := by
  letI := attempt.function
  let G := insert (⟨x, y⟩ₖ : V) g
  have old (p z : V) (inDomain : p ∈ domain g) : (⟨p, z⟩ₖ : V) ∈ G ↔ (⟨p, z⟩ₖ : V) ∈ g := by
    rw [show G = insert (⟨x, y⟩ₖ : V) g from rfl, mem_insert]
    exact ⟨fun h => h.resolve_left (fun eq => outside ((kpair_inj eq).1 ▸ inDomain)), Or.inr⟩
  have changed : domain G = insert x (domain g) := domain_insert (R := g) (x := x) (y := y)
  refine ⟨IsFunction.insert g x y outside, ?_, ?_, ?_⟩
  · intro a inside
    rw [changed] at inside
    rcases mem_insert.mp inside with rfl | present
    · exact inW
    · exact attempt.bounded a present
  · intro a inside p hp before
    rw [changed] at inside ⊢
    apply mem_insert.mpr
    rcases mem_insert.mp inside with rfl | present
    · exact .inr (covers p hp before)
    · exact .inr (attempt.lower a present p hp before)
  · intro a b picked z
    rcases mem_insert.mp picked with same | present
    · obtain ⟨rfl, rfl⟩ := kpair_inj same
      rw [image z]
      exact exists_congr fun p => and_congr_right fun hp => and_congr_right fun before =>
        (old p z (covers p hp before)).symm
    · rw [attempt.equation a b present z]
      exact exists_congr fun p => and_congr_right fun hp => and_congr_right fun before =>
        (old p z (attempt.lower a (mem_domain_of_kpair_mem present) p hp before)).symm

/-- Well-founded recursion for the collapse equations in a ZF model.
Collection forms a set of coherent partial graphs inside the model. -/
theorem collapse_attempt_exists (W : V) (R : V → V → Prop) (defined : ℒₛₑₜ-relation[V] R)
    (wf : InternallyWellFounded W R) : ∃ g, Attempt W R g ∧ domain g = W := by
  let good (x : V) := ∃ g, Attempt W R g ∧ x ∈ domain g
  have goodDef : ℒₛₑₜ-predicate[V] good := by
    have partials := attempt_definable W R defined
    unfold good
    definability
  have enough : ∀ x ∈ W, good x := by
    intro x hx
    by_contra failure
    let bad := sep W (fun x => ¬good x) goodDef.not
    have record (p : V) : p ∈ bad ↔ p ∈ W ∧ ¬good p := by simp only [bad, mem_sep_iff]
    obtain ⟨a, absent, minimal⟩ := wf bad (fun p hp => ((record p).mp hp).1) ⟨x, (record x).mpr ⟨hx, failure⟩⟩
    have ready (p : V) (hp : p ∈ W) (before : R p a) : good p := by
      by_contra missing
      exact minimal p ((record p).mpr ⟨hp, missing⟩) before
    let lower := sep W (fun p => R p a) (by definability)
    have read (p : V) : p ∈ lower ↔ p ∈ W ∧ R p a := by simp only [lower, mem_sep_iff]
    obtain ⟨g, valid, covers⟩ := collect_attempts wf defined lower (fun p hp =>
      ready p ((read p).mp hp).1 ((read p).mp hp).2)
    have out : a ∉ domain g := fun here => ((record a).mp absent).2 ⟨g, valid, here⟩
    letI := valid.function
    obtain ⟨y, image⟩ := replacement_rel_exists_of_mem_existsUnique lower (fun p z => (⟨p, z⟩ₖ : V) ∈ g)
      (fun p hp => exists_unique_of_mem_function (IsFunction.mem_function g) p (covers p hp)) (by definability)
    have exactImage (z : V) : z ∈ y ↔ ∃ p ∈ W, R p a ∧ (⟨p, z⟩ₖ : V) ∈ g := by
      simp only [image, read, and_assoc]
    have grown := valid.attach ((record a).mp absent).1 out (fun p hp before => covers p ((read p).mpr ⟨hp, before⟩)) exactImage
    exact ((record a).mp absent).2 ⟨_, grown, mem_domain_iff.mpr ⟨y, mem_insert.mpr (.inl rfl)⟩⟩
  obtain ⟨g, valid, covers⟩ := collect_attempts wf defined W enough
  exact ⟨g, valid, subset_antisymm valid.bounded covers⟩

end OpenTuring.SetTheory.Collapse
