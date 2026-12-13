module
public import OpenTuring.Theory.I0.Iteration.Forcing.Rank.LevyName
public import OpenTuring.SetTheory.Forcing.Rank.SuccessorTail

public section

open OpenTuring.OmegaInterpretation
namespace OpenTuring.SetTheory.Forcing
open OpenTuring.Theory.I0.Iteration
open OpenTuring.SetTheory (MembershipEndEmbedding)
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Rank (cumulativeLevel)
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] [Countable V]
variable {Q o one : V} (trans : ∀ a ∈ Q, ∀ b ∈ Q, ∀ c ∈ Q, Refines o a b → Refines o b c → Refines o a c)
variable (refl : ∀ p ∈ Q, Refines o p p) (inQ : one ∈ Q) (top : ∀ p ∈ Q, Refines o p one)

/-- One step of the Woodin iteration. Starting from any initial order,
the next forcing is the collapse of the rank computed after the initial
forcing. All generics for the successor order project onto generics
for the initial order and then onto generics for this exact collapse. -/
theorem levy_successor_stage (γ δ : V) (positive : (∅ : V) ∈ γ) :
    let A := rankLevyName Q o one γ δ
    let P := successorPoset Q o A
    let R := successorOrder Q o A
    (∀ p ∈ P, Refines R p p) ∧
        (∀ a ∈ P, ∀ b ∈ P, ∀ c ∈ P, Refines R a b → Refines R b c → Refines R a c) ∧
        (⟨one,∅⟩ₖ : V) ∈ P ∧ (∀ p ∈ P, Refines R p (⟨one,∅⟩ₖ : V)) ∧
        ∀ G : GroundGeneric P (Refines R), ∃ H : GroundGeneric Q (Refines o),
          letI := generic_extension_zf trans H refl inQ top
          let N := genericNameModel trans H refl
          let C := levy (check trans H refl one γ) (cumulativeLevel (check trans H refl one δ))
          (∀ q, H.holds q ↔ q ∈ Q ∧ ∃ p, G.holds p ∧ Refines o (kpair.π₁ p) q) ∧
          ∃ K : GroundGeneric C (Refines (extensionOrder C)), ∀ z,
            K.holds z ↔ z ∈ C ∧ ∃ a, G.holds a ∧ z ⊆ N.val (kpair.π₂ a) := by
  let A := rankLevyName Q o one γ δ
  have named := rank_levy_name trans refl inQ top γ δ
  let P := successorPoset Q o A
  let R := successorOrder Q o A
  have emptyIn (H : GroundGeneric Q (Refines o)) : letI := generic_extension_zf trans H refl inQ top
      (∅ : GenericExtension trans H refl) ∈ (genericNameModel trans H refl).val A := by
    letI := generic_extension_zf trans H refl inQ top
    let j := checkEmbedding trans H refl inQ top
    rw [named H]
    apply levy_empty
    exact j.map_empty ▸ (j.mem_iff _ _).mpr positive
  obtain ⟨rP,tP,last,topP⟩ := successor_order_laws trans refl inQ top emptyIn
  obtain ⟨π,fn,first,mono,lift⟩ := successor_projection (A := A) trans refl inQ top
  refine ⟨rP,tP,last,topP,fun G => ?_⟩
  obtain ⟨H,projects⟩ := G.project fn refl trans mono lift
  letI := generic_extension_zf trans H refl inQ top
  let N := genericNameModel trans H refl
  let j := checkEmbedding trans H refl inQ top
  obtain ⟨J,selected⟩ := quotient_generic trans refl H inQ top tP rP G fn mono lift projects
  obtain ⟨K,picks⟩ := successor_iterand_generic trans refl H inQ top first J
  refine ⟨H,fun q => (projects q).trans (and_congr_right fun _ => exists_congr fun p =>
    and_congr_right fun hp => by rw [first p (G.condition _ hp)]),?_⟩
  rw [← named H]
  refine ⟨K,fun z => (picks z).trans (and_congr_right fun _ => ?_)⟩
  constructor
  · rintro ⟨a,_,ha,sub⟩
    obtain ⟨b,hb,eq⟩ := (selected _).mp ha
    have same : a = b := j.toEmbedding.injective eq
    exact ⟨a,same.symm ▸ hb,sub⟩
  · rintro ⟨a,ha,sub⟩
    exact ⟨a,G.condition _ ha,(selected _).mpr ⟨a,ha,rfl⟩,sub⟩

end OpenTuring.SetTheory.Forcing
