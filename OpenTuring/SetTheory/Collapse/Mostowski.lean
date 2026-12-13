module
public import OpenTuring.SetTheory.Collapse.Recursion

@[expose] public section
namespace OpenTuring.SetTheory.Collapse
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

def InternallyExtensional (W : V) (R : V → V → Prop) : Prop :=
  ∀ x ∈ W, ∀ y ∈ W, (∀ p ∈ W, R p x ↔ R p y) → x = y

structure MostowskiCollapse (W : V) (R : V → V → Prop) (values graph : V) : Prop where
  transitive : IsTransitive values
  function : graph ∈ values ^ W
  onto : range graph = values
  reflects : ∀ a b x y, (⟨a, x⟩ₖ : V) ∈ graph → (⟨b, y⟩ₖ : V) ∈ graph →
    (a = b ↔ x = y) ∧ (R a b ↔ x ∈ y)

private theorem Attempt.injective {W g : V} {R : V → V → Prop} (attempt : Attempt W R g)
    (domainEq : domain g = W) (extensional : InternallyExtensional W R) {a b x : V}
    (left : (⟨a, x⟩ₖ : V) ∈ g) (right : (⟨b, x⟩ₖ : V) ∈ g) : a = b := by
  by_contra differs
  let repeated (y : V) := ∃ p q, (⟨p, y⟩ₖ : V) ∈ g ∧ (⟨q, y⟩ₖ : V) ∈ g ∧ p ≠ q
  let bad := sep (range g) repeated (by unfold repeated; definability)
  have record (y : V) : y ∈ bad ↔ y ∈ range g ∧ repeated y := by simp only [bad, mem_sep_iff]
  letI : IsNonempty bad := ⟨x, (record x).mpr ⟨mem_range_of_kpair_mem left, a, b, left, right, differs⟩⟩
  obtain ⟨y, earliest, smaller⟩ := SetTheory.foundation bad
  obtain ⟨_, p, q, pAt, qAt, clash⟩ := (record y).mp earliest
  have transfer (first second : V) (firstAt : (⟨first, y⟩ₖ : V) ∈ g)
      (secondAt : (⟨second, y⟩ₖ : V) ∈ g) (t : V) (ht : t ∈ W) (before : R t first) : R t second := by
    obtain ⟨z, atZ⟩ := mem_domain_iff.mp (domainEq.symm ▸ ht)
    have inside := (attempt.equation first y firstAt z).mpr ⟨t, ht, before, atZ⟩
    obtain ⟨u, _, earlier, other⟩ := (attempt.equation second y secondAt z).mp inside
    have equal : t = u := by
      by_contra ne
      exact smaller z ((record z).mpr ⟨mem_range_of_kpair_mem atZ, t, u, atZ, other, ne⟩) inside
    exact equal.symm ▸ earlier
  apply clash
  exact extensional p (domainEq ▸ mem_domain_of_kpair_mem pAt) q (domainEq ▸ mem_domain_of_kpair_mem qAt)
    (fun t ht => ⟨transfer p q pAt qAt t ht, transfer q p qAt pAt t ht⟩)

/-- Mostowski collapse in an arbitrary model of ZF. Well-foundedness
quantifies over the model's own subsets of the given set. -/
theorem mostowski_collapse (W : V) (R : V → V → Prop) (defined : ℒₛₑₜ-relation[V] R)
    (wf : InternallyWellFounded W R) (extensional : InternallyExtensional W R) :
    ∃ values graph, MostowskiCollapse W R values graph := by
  obtain ⟨g, attempt, domainEq⟩ := collapse_attempt_exists W R defined wf
  letI := attempt.function
  refine ⟨range g, g, ?_, domainEq ▸ IsFunction.mem_function g, rfl, ?_⟩
  · constructor
    intro y inRange z member
    obtain ⟨b, byPair⟩ := mem_range_iff.mp inRange
    obtain ⟨a, _, _, azPair⟩ := (attempt.equation b y byPair z).mp member
    exact mem_range_of_kpair_mem azPair
  · intro a b x y left right
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · rintro rfl
      exact IsFunction.unique left right
    · rintro rfl
      exact attempt.injective domainEq extensional left right
    · intro before
      exact (attempt.equation b y right x).mpr ⟨a, domainEq ▸ mem_domain_of_kpair_mem left, before, left⟩
    · intro inside
      obtain ⟨p, _, before, pAt⟩ := (attempt.equation b y right x).mp inside
      exact (attempt.injective domainEq extensional left pAt).symm ▸ before

private theorem MostowskiCollapse.attempt {W values g : V} {R : V → V → Prop}
    (collapse : MostowskiCollapse W R values g) : Attempt W R g := by
  have domainEq := domain_eq_of_mem_function collapse.function
  refine ⟨IsFunction.of_mem collapse.function, fun _ inside => domainEq ▸ inside,
    fun _ _ _ inside _ => domainEq.symm ▸ inside, fun b y byPair z => ?_⟩
  constructor
  · intro member
    have yIn := (mem_of_mem_functions collapse.function byPair).2
    have zIn := collapse.transitive.transitive y yIn z member
    obtain ⟨a, az⟩ := mem_range_iff.mp (collapse.onto.symm ▸ zIn)
    exact ⟨a, (mem_of_mem_functions collapse.function az).1, (collapse.reflects a b z y az byPair).2.mpr member, az⟩
  · rintro ⟨a, _, related, az⟩
    exact (collapse.reflects a b z y az byPair).2.mp related

/-- The collapse of a set containing a transitive subset fixes every
element of that subset, including any named transitive base. -/
theorem MostowskiCollapse.fixes_transitive_subset {H T g A x y : V}
    (collapse : MostowskiCollapse H (fun a b : V => a ∈ b) T g)
    (transitive : IsTransitive A) (included : A ⊆ H)
    (inside : x ∈ A) (reads : (⟨x, y⟩ₖ : V) ∈ g) : y = x := by
  by_contra failure
  let Moves (a : V) := ∃ z : V, (⟨a, z⟩ₖ : V) ∈ g ∧ z ≠ a
  let bad := sep A Moves (by unfold Moves; definability)
  have record (a : V) : a ∈ bad ↔ a ∈ A ∧ Moves a := mem_sep_iff
  letI : IsNonempty bad := ⟨x, (record x).mpr ⟨inside, y, reads, failure⟩⟩
  obtain ⟨a, ha, minimal⟩ := SetTheory.foundation bad
  obtain ⟨inA, b, edge, different⟩ := (record a).mp ha
  have earlier (t z : V) (ht : t ∈ a) (atZ : (⟨t, z⟩ₖ : V) ∈ g) : z = t := by
    by_contra wrong
    exact minimal t ((record t).mpr ⟨transitive.transitive a inA t ht, z, atZ, wrong⟩) ht
  apply different
  apply mem_ext_iff.mpr
  intro t
  constructor
  · intro ht
    obtain ⟨z, _, below, atT⟩ := (collapse.attempt.equation a b edge t).mp ht
    exact (earlier z t below atT).symm ▸ below
  · intro ht
    have sub := included t (transitive.transitive a inA t ht)
    obtain ⟨z, _, atZ⟩ := exists_of_mem_function collapse.function t sub
    have inImage := (collapse.attempt.equation a b edge z).mpr ⟨t, sub, ht, atZ⟩
    exact earlier t z ht atZ ▸ inImage

/-- The internal collapse is unique as a set graph and as a transitive
range, so a model can use the collapse as a definable operation. -/
theorem MostowskiCollapse.unique {W A B f g : V} {R : V → V → Prop} (wf : InternallyWellFounded W R)
    (first : MostowskiCollapse W R A f) (second : MostowskiCollapse W R B g) : f = g ∧ A = B := by
  have included {X Y p q : V} (left : MostowskiCollapse W R X p) (right : MostowskiCollapse W R Y q) : p ⊆ q := by
    intro edge he
    obtain ⟨a, ha, x, _, rfl⟩ := mem_prod_iff.mp (subset_prod_of_mem_function left.function edge he)
    obtain ⟨y, _, next⟩ := exists_of_mem_function right.function a ha
    have same := Attempt.agree wf left.attempt right.attempt he next
    exact same.symm ▸ next
  have graphs := subset_antisymm (included first second) (included second first)
  exact ⟨graphs, first.onto.symm.trans ((congrArg range graphs).trans second.onto)⟩

theorem wellFounded_of_membership_ranking {W A f : V} {R : V → V → Prop}
    (function : f ∈ A ^ W)
    (decreases : ∀ a b x y : V, (⟨a,x⟩ₖ : V) ∈ f → (⟨b,y⟩ₖ : V) ∈ f → R a b → x ∈ y) : InternallyWellFounded W R := by
  intro S included populated
  let outputs := range (f ↾ S)
  have image (y : V) : y ∈ outputs ↔ ∃ x ∈ S, (⟨x, y⟩ₖ : V) ∈ f := by
    change y ∈ range (f ↾ S) ↔ _
    simp [mem_range_iff, kpair_mem_restrict_iff, and_comm]
  obtain ⟨a, ha⟩ := populated.nonempty
  obtain ⟨y, _, edge⟩ := exists_of_mem_function function a (included a ha)
  letI : IsNonempty outputs := ⟨y, (image _).mpr ⟨a, ha, edge⟩⟩
  obtain ⟨least, shown, minimal⟩ := SetTheory.foundation outputs
  obtain ⟨first, firstIn, firstPair⟩ := (image least).mp shown
  refine ⟨first, firstIn, fun p hp related => ?_⟩
  obtain ⟨q, _, edgeQ⟩ := exists_of_mem_function function p (included p hp)
  exact minimal q ((image q).mpr ⟨p, hp, edgeQ⟩) (decreases p first q least edgeQ firstPair related)

theorem MostowskiCollapse.source_wellFounded {W A f : V} {R : V → V → Prop}
    (collapse : MostowskiCollapse W R A f) : InternallyWellFounded W R :=
  wellFounded_of_membership_ranking collapse.function fun a b x y left right =>
    (collapse.reflects a b x y left right).2.mp

end OpenTuring.SetTheory.Collapse
