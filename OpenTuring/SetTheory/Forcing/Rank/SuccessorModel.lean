module
public import OpenTuring.SetTheory.Forcing.Rank.OrderIso
public import OpenTuring.SetTheory.Forcing.Rank.SuccessorRecovery

public section

open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory
namespace OpenTuring.SetTheory.Forcing
open OpenTuring.SetTheory
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] [Countable V]
variable {Q o A one : V}
variable (trans : ∀ a ∈ Q, ∀ b ∈ Q, ∀ c ∈ Q, Refines o a b → Refines o b c → Refines o a c)
variable (refl : ∀ p ∈ Q, Refines o p p) (inQ : one ∈ Q) (top : ∀ p ∈ Q, Refines o p one)
variable (emptyIn : ∀ H : GroundGeneric Q (Refines o), letI := generic_extension_zf trans H refl inQ top
    (∅ : GenericExtension trans H refl) ∈ (genericNameModel trans H refl).val A)

/-- A successor extension is the actual extension by the interpreted
second forcing over its initial generic. Its isomorphism identifies
the original checks with iterated checks. -/
theorem successor_extension (G : GroundGeneric (successorPoset Q o A) (Refines (successorOrder Q o A)))
    (H : GroundGeneric Q (Refines o))
    (initial : ∀ p, H.holds p ↔ p ∈ Q ∧ ∃ u, G.holds u ∧ Refines o (kpair.π₁ u) p) :
    letI := generic_extension_zf trans H refl inQ top
    let C := (genericNameModel trans H refl).val A
    have laws := successor_order_laws trans refl inQ top emptyIn
    ∃ K : GroundGeneric C (Refines (extensionOrder C)),
      ∃ e : GenericExtension laws.2.1 G laws.1 ≃ GenericExtension (extensionOrder_trans C) K (extensionOrder_refl C),
        (∀ a b, a ∈ b ↔ e a ∈ e b) ∧ ∀ x : V,
          e (check laws.2.1 G laws.1 (⟨one,∅⟩ₖ : V) x) =
            check (extensionOrder_trans C) K (extensionOrder_refl C) ∅ (check trans H refl one x) := by
  letI := generic_extension_zf trans H refl inQ top
  let P := successorPoset Q o A
  let R := successorOrder Q o A
  let N := genericNameModel trans H refl
  let C := N.val A
  let j := checkEmbedding trans H refl inQ top
  obtain ⟨rP,tP,inP,topP⟩ := successor_order_laws trans refl inQ top emptyIn
  obtain ⟨π,fn,first,mono,lift⟩ := successor_projection (A := A) trans refl inQ top
  have projects (p : V) : H.holds p ↔ p ∈ Q ∧ ∃ u, G.holds u ∧ Refines o (value π u) p :=
    (initial p).trans (and_congr_right fun _ => exists_congr fun u => and_congr_right fun hu => by rw [first _ (G.condition _ hu)])
  obtain ⟨J,selectJ⟩ := quotient_generic trans refl H inQ top tP rP G fn mono lift projects
  have laws := quotient_order trans refl H inQ top tP rP G fn projects inP topP
  obtain ⟨e₁,mem₁,check₁⟩ := quotient_equiv trans refl H inQ top tP rP G inP topP fn projects J selectJ
  obtain ⟨σ,sf,evalσ,K,projectsK,tail⟩ := successor_iterand_presentation trans refl H inQ top first J
  have readsJ (a : V) : J.holds (j.toEmbedding a) ↔ G.holds a := by
    constructor
    · intro valid
      obtain ⟨b,hb,eq⟩ := (selectJ _).mp valid
      exact (j.toEmbedding.injective eq).symm ▸ hb
    · intro ha
      exact (selectJ _).mpr ⟨a,ha,rfl⟩
  have readsK (z : GenericExtension trans H refl) : K.holds z ↔ z ∈ C ∧ ∃ a, G.holds a ∧ z ⊆ N.val (kpair.π₂ a) := by
    apply (tail z).trans
    apply and_congr_right
    intro _
    exact ⟨fun ⟨a,_,h,sub⟩ => ⟨a,(readsJ a).mp h,sub⟩,fun ⟨a,h,sub⟩ => ⟨a,G.condition a h,(readsJ a).mpr h,sub⟩⟩
  have recover (p : GenericExtension trans H refl) (hp : p ∈ quotientPoset trans refl H P π one) :
      J.holds p ↔ K.holds (value σ p) := by
    obtain ⟨a,ha,hh,rfl⟩ := (quotientPoset_reads trans refl H P π one p).mp hp
    rw [first a ha] at hh
    rw [evalσ a ha hh]
    exact (readsJ a).trans ((successor_generic_iff trans refl H inQ top G initial readsK ha).trans (and_iff_right hh))
  have topC (p : GenericExtension trans H refl) (hp : p ∈ C) : Refines (extensionOrder C) p ∅ :=
    extensionOrder_iff.mpr ⟨hp,emptyIn H,empty_subset _⟩
  obtain ⟨e₂,mem₂,check₂⟩ := recoverable_projection_equiv J K sf laws.2.1 laws.1 laws.2.2.1 laws.2.2.2
    (extensionOrder_trans C) (extensionOrder_refl C) (emptyIn H) topC projectsK recover
  let e := e₁.symm.trans e₂
  refine ⟨K,e,fun a b => ?_,fun x => ?_⟩
  · have back : a ∈ b ↔ e₁.symm a ∈ e₁.symm b := by
      simpa only [Equiv.apply_symm_apply] using (mem₁ (e₁.symm a) (e₁.symm b)).symm
    exact back.trans (mem₂ _ _)
  · change e₂ (e₁.symm _) = _
    rw [← check₁ x,Equiv.symm_apply_apply,check₂]

end OpenTuring.SetTheory.Forcing
