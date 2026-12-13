module
public import OpenTuring.SetTheory.Forcing.EvaluationGraph
public import OpenTuring.SetTheory.Forcing.CarrierEnumeration
public import OpenTuring.SetTheory.Choice.CarrierEnumeration

@[expose] public section
namespace OpenTuring.SetTheory.MembershipEndEmbedding
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.Choice
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {M : Type} [SetStructure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙] (j : MembershipEndEmbedding V M)
local notation "f" => j.toEmbedding

theorem map_cover {Y B : V} (cover : OrdinalCover Y B) : OrdinalCover (f Y) (f B) := by
  obtain ⟨α,g,fn,onto⟩ := cover
  let β : Ordinal M := ⟨f α.val,j.map_ordinal α.val α.ordinal⟩
  have valid : f g ∈ f B ^ (f Y ×ˢ β.val) := j.map_product Y α.val ▸ j.map_function fn
  refine ⟨β,f g,valid,mem_ext_iff.mpr fun z => ⟨range_subset_of_mem_function valid z,fun hz => ?_⟩⟩
  obtain ⟨b,hb,rfl⟩ := (j.mem_image_iff z B).mp hz
  obtain ⟨a,edge⟩ := mem_range_iff.mp (onto.symm ▸ hb)
  exact mem_range_of_kpair_mem ((j.edge_iff g a b).mpr edge)

end OpenTuring.SetTheory.MembershipEndEmbedding
namespace OpenTuring.SetTheory.Forcing
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.Choice
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

variable {Q order one Y : V}
variable (trans : ∀ a ∈ Q, ∀ b ∈ Q, ∀ c ∈ Q, Refines order a b → Refines order b c → Refines order a c)
variable (G : GroundGeneric Q (Refines order)) (refl : ∀ p ∈ Q, Refines order p p)
variable (topIn : one ∈ Q) (top : ∀ p ∈ Q, Refines order p one)

/-- Ground carrier covers suffice for every inhabited extension set:
its active members are a subset of the evaluations of a ground set of
names, and nonempty subsets inherit a carrier cover in ZF. -/
theorem generic_carrier_covers (covers : ∀ B : V, IsNonempty B → OrdinalCover Y B) :
    letI := generic_extension_zf trans G refl topIn top
    ∀ S : GenericExtension trans G refl, IsNonempty S → OrdinalCover (check trans G refl one Y) S := by
  let := generic_extension_zf trans G refl topIn top
  let j := checkEmbedding trans G refl topIn top
  let N := genericNameModel trans G refl
  intro S populated
  obtain ⟨a,rfl⟩ := N.onto S
  let B := domain a
  have subset : N.val a ⊆ N.val (B ×ˢ Q) := by
    intro z hz
    obtain ⟨b,p,entry,_,same⟩ := (N.members z a).mp hz
    exact (N.full_name B z).mpr ⟨b,mem_domain_of_kpair_mem entry,same⟩
  obtain ⟨z,hz⟩ := populated.nonempty
  obtain ⟨b,p,entry,_,_⟩ := (N.members z a).mp hz
  have inhabited : IsNonempty B := ⟨b,mem_domain_of_kpair_mem entry⟩
  obtain ⟨g,fn,onto⟩ := evaluation_graph trans G refl topIn top B
  exact ((j.map_cover (covers B inhabited)).comp fn onto).subset subset populated

theorem generic_choice_of_enumeration (covers : ∀ B : V, IsNonempty B → OrdinalCover Y B)
    (enumerates : letI := generic_extension_zf trans G refl topIn top
      ∃ α : Ordinal (GenericExtension trans G refl), ∃ g ∈ (check trans G refl one Y) ^ α.val,
        range g = check trans G refl one Y) :
    (GenericExtension trans G refl)↓[ℒₛₑₜ] ⊧ Axiom.choice := by
  let := generic_extension_zf trans G refl topIn top
  obtain ⟨α,g,fn,onto⟩ := enumerates
  exact OpenTuring.SetTheory.Choice.choice_of_carrier_enumeration α fn onto (generic_carrier_covers trans G refl topIn top covers)

include topIn top in
/-- In the actual history collapse, the generic condition union supplies
the ordinal enumeration needed for full Choice in the name quotient. -/
theorem generic_choice {θ : Ordinal V} (closed : (∀ β < θ, β.succ < θ))
    (positive : (0 : V) ∈ θ.val) (pop : IsNonempty Y) (hQ : Q = historySpace θ.val Y)
    (orderReads : ∀ p ∈ Q, ∀ q ∈ Q, Refines order p q ↔ q ⊆ p)
    (covers : ∀ B : V, IsNonempty B → OrdinalCover Y B) :
    (GenericExtension trans G refl)↓[ℒₛₑₜ] ⊧ Axiom.choice := by
  let := generic_extension_zf trans G refl topIn top
  let j := checkEmbedding trans G refl topIn top
  let β : Ordinal (GenericExtension trans G refl) := ⟨j.toEmbedding θ.val,j.map_ordinal θ.val θ.ordinal⟩
  obtain ⟨g,fn,onto⟩ := generic_carrier_enumeration trans G refl closed positive pop hQ orderReads topIn top
  exact generic_choice_of_enumeration trans G refl topIn top covers ⟨β,g,fn,onto⟩

end OpenTuring.SetTheory.Forcing
