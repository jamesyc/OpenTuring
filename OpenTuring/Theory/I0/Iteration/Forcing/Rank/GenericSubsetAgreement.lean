module
public import OpenTuring.Theory.I0.Iteration.Choice.ChoiceForcingRankGenericEmbedding

public section

open OpenTuring.OmegaInterpretation
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.SetTheory.MembershipEndEmbedding
open OpenTuring.Theory.I0.Iteration
open OpenTuring.SetTheory.Forcing
open OpenTuring.SetTheory (MembershipEndEmbedding)
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.FirstOrder.MembershipFragment (Formula)
open OpenTuring.SetTheory.Graphs
variable {V W : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable [SetStructure W] [Nonempty W] [W↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable (e : MembershipEndEmbedding V W)
local notation "j" => e.toEmbedding

/-- Agreement on subsets descends along a common ground surjection.
The inverse image of a subset suffices, without choosing a section. -/
theorem subset_agreement_image {A B f : V} (fn : f ∈ B ^ A) (onto : range f = B)
    (agree : ∀ d ⊆ j A, ∃ c, j c = d) : ∀ d ⊆ j B, ∃ c, j c = d := by
  intro d sub
  let test (a : W) := value (j f) a ∈ d
  have dt : ℒₛₑₜ-predicate[W] test := by unfold test; definability
  let t := sep (j A) test dt
  obtain ⟨c,eq⟩ := agree t (fun z hz => (mem_sep_iff.mp hz).1)
  have read (a : V) : a ∈ c ↔ a ∈ A ∧ j (value f a) ∈ d := by
    rw [← e.mem_iff a c,eq]
    refine mem_sep_iff.trans ⟨fun ⟨ha,yes⟩ => ?_,fun ⟨ha,yes⟩ => ?_⟩
    · have h := (e.mem_iff a A).mp ha
      exact ⟨h,(e.map_function_value fn h).symm ▸ yes⟩
    · exact ⟨(e.mem_iff a A).mpr ha,(congrArg (fun b : W => b ∈ d) (e.map_function_value fn ha)).mp yes⟩
  refine ⟨range (f ↾ c),mem_ext_iff.mpr fun z => ?_⟩
  rw [e.mem_image_iff]
  constructor
  · rintro ⟨v,hv,rfl⟩
    obtain ⟨a,edge⟩ := mem_range_iff.mp hv
    obtain ⟨edge,ac⟩ := kpair_mem_restrict_iff.mp edge
    letI := IsFunction.of_mem fn
    exact value_of_entry edge ▸ ((read a).mp ac).2
  · intro hz
    obtain ⟨v,hv,rfl⟩ := (e.mem_image_iff z B).mp (sub z hz)
    obtain ⟨a,edge⟩ := mem_range_iff.mp (onto.symm ▸ hv)
    have aa := (mem_of_mem_functions fn edge).1
    letI := IsFunction.of_mem fn
    exact ⟨v,mem_range_of_kpair_mem (kpair_mem_restrict_iff.mpr ⟨edge,(read a).mpr ⟨aa,(value_of_entry edge).symm ▸ hz⟩⟩),rfl⟩

/-- Forcing with a common poset preserves subset agreement on the
values of a pool of names if both grounds contain the same subsets
of the pool times the poset. Separation gives a name in that product. -/
theorem extendGeneric_subset_agreement {P o one B : V}
    (subsets : ∀ d ⊆ j P, ∃ a : V, j a = d) (laws : Iteration.OrderLaws P o one)
    (G : GroundGeneric P (Refines o)) (pool : ∀ d ⊆ j (B ×ˢ P), ∃ a : V, j a = d) :
    let H := e.extendGeneric subsets G
    let big := e.map_order_laws laws
    let M := genericNameModel laws.2.1 G laws.1
    let N := genericNameModel big.2.1 H big.1
    ∃ L : MembershipEndEmbedding (GenericExtension laws.2.1 G laws.1) (GenericExtension big.2.1 H big.1),
      (∀ a : V, L.toEmbedding (M.val a) = N.val (j a)) ∧
      (∀ a : V, L.toEmbedding (check laws.2.1 G laws.1 one a) = check big.2.1 H big.1 (j one) (j a)) ∧
      ∀ y ⊆ N.val (j (B ×ˢ P)), ∃ x, L.toEmbedding x = y := by
  let H := e.extendGeneric subsets G
  let big := e.map_order_laws laws
  letI := generic_extension_zf big.2.1 H big.1 big.2.2.1 big.2.2.2
  let M := genericNameModel laws.2.1 G laws.1
  let N := genericNameModel big.2.1 H big.1
  obtain ⟨L,values,checks⟩ := e.extendGeneric_embedding subsets laws G
  refine ⟨L,values,checks,fun y sub => ?_⟩
  obtain ⟨v,hv⟩ := N.onto y
  obtain ⟨n,small,read⟩ := N.comprehension_name (j B) (.mem 0 1 : Formula 2) ![v]
  obtain ⟨a,eq⟩ := pool n ((e.map_product B P).symm ▸ small)
  refine ⟨M.val a,?_⟩
  rw [values,eq]
  apply mem_ext_iff.mpr
  intro z
  have law : z ∈ N.val n ↔ (∃ b ∈ j B, N.val b = z) ∧ z ∈ N.val v := read z
  rw [hv] at law
  apply law.trans
  refine ⟨And.right,fun hz => ⟨?_,hz⟩⟩
  have inPool : z ∈ N.val ((j B) ×ˢ (j P)) := e.map_product B P ▸ sub z hz
  obtain ⟨b,hb,rfl⟩ := (N.full_name _ _).mp inPool
  exact ⟨b,hb,rfl⟩

end OpenTuring.SetTheory.MembershipEndEmbedding

namespace OpenTuring.SetTheory.Forcing
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.FirstOrder.MembershipFragment (Formula)
variable {V M : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable [SetStructure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙] {P o : V}

/-- If B is a pool of names, subsets of their values are named by
subsets of B × P. The identity uses Separation in the ground. -/
theorem NameModel.full_power_name (N : NameModel P o M) (B : V) :
    N.val ((℘ (B ×ˢ P)) ×ˢ P) = ℘ (N.val (B ×ˢ P)) := by
  apply mem_ext_iff.mpr
  intro y
  rw [N.full_name,mem_power_iff]
  constructor
  · rintro ⟨s,small,rfl⟩ z hz
    obtain ⟨a,p,edge,hp,rfl⟩ := (N.members z s).mp hz
    exact (N.members _ _).mpr ⟨a,p,mem_power_iff.mp small _ edge,hp,rfl⟩
  · intro sub
    obtain ⟨v,rfl⟩ := N.onto y
    obtain ⟨s,small,read⟩ := N.comprehension_name B (.mem 0 1 : Formula 2) ![v]
    refine ⟨s,mem_power_iff.mpr small,mem_ext_iff.mpr (fun z => ?_)⟩
    have test : z ∈ N.val s ↔ (∃ b ∈ B, N.val b = z) ∧ z ∈ N.val v := read z
    exact test.trans ⟨And.right,fun hz => ⟨(N.full_name B z).mp (sub z hz),hz⟩⟩

end OpenTuring.SetTheory.Forcing
