module
public import OpenTuring.Theory.I0.Iteration.Choice.ChoiceForcingWidthRegularDense

public section

open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.SetTheory.Forcing
open OpenTuring.Theory.I0.Iteration
open OpenTuring.SetTheory (MembershipEndEmbedding)
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.OrdinalChoice OpenTuring.SetTheory.Graphs
open OpenTuring.SetTheory.Rank (cumulativeLevel)

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {Q order one : V}
variable (tr : ∀ a ∈ Q, ∀ b ∈ Q, ∀ c ∈ Q, Refines order a b → Refines order b c → Refines order a c)
variable (G : GroundGeneric Q (Refines order)) (re : ∀ p ∈ Q, Refines order p p)
variable (inQ : one ∈ Q) (top : ∀ p ∈ Q, Refines order p one)

private theorem bounded_decision_defined (Q r i σ δ : V) : ℒₛₑₜ-predicate[V] (fun t =>
    (∃ v ∈ σ, Supports Q r (⟨i,v⟩ₖ : V) t) ∨
      ∀ u ∈ Q, t ⊆ u → ∀ v ∈ δ, ¬Supports Q r (⟨i,v⟩ₖ : V) u) := by
  have d : ℒₛₑₜ-relation[V] (fun v t => Supports Q r (⟨i,v⟩ₖ : V) t) := by
    unfold Supports
    definability
  definability

/-- The Levy collapse at a strongly inaccessible rank preserves regularity
of the cutoff in the generic quotient. Only shorter ground DC is used. -/
theorem levy_preserves_cutoff_regularity (γ δ : Ordinal V) (low : γ < δ)
    (nat : (ω : V) ⊆ γ.val) (lim : OpenTuring.SetTheory.Rank.SuccClosed γ) (reg : RegularLength γ.val)
    (dc : ∀ i : Ordinal V, i < γ → HistoryChoice i.val)
    (big : Iteration.Inaccessible δ.val) (closed : OpenTuring.SetTheory.Rank.SuccClosed δ)
    (poset : Q = levy γ.val (cumulativeLevel δ.val))
    (orderReads : ∀ p ∈ Q, ∀ q ∈ Q, Refines order p q ↔ q ⊆ p) :
    letI := generic_extension_zf tr G re inQ top
    RegularLength (check tr G re one δ.val) := by
  letI := generic_extension_zf tr G re inQ top
  let j := checkEmbedding tr G re inQ top
  intro A hA f ff
  letI := IsFunction.of_mem ff
  obtain ⟨a,ha,rfl⟩ := (j.mem_image A δ.val).mp hA
  obtain ⟨r,_,reads⟩ := ground_subset_presentation (one := one) tr G re (a ×ˢ δ.val) orderReads f
  obtain ⟨σ,hσ,bound⟩ := levy_bounded_decisions γ δ (δ.ordinal.of_mem ha).toOrdinal low ha nat lim reg dc big closed r
  subst Q
  refine ⟨j.toEmbedding σ,(j.mem_iff _ _).mpr hσ,fun z hz => ?_⟩
  obtain ⟨x,edge⟩ := mem_range_iff.mp hz
  obtain ⟨hx,hz⟩ := mem_of_mem_functions ff edge
  obtain ⟨i,hi,rfl⟩ := (j.mem_image x a).mp hx
  obtain ⟨y,hy,rfl⟩ := (j.mem_image z δ.val).mp hz
  let Q := levy γ.val (cumulativeLevel δ.val)
  let good (t : V) := (∃ v ∈ σ, Supports Q r (⟨i,v⟩ₖ : V) t) ∨
    ∀ u ∈ Q, t ⊆ u → ∀ v ∈ δ.val, ¬Supports Q r (⟨i,v⟩ₖ : V) u
  have dGood : ℒₛₑₜ-predicate[V] good := bounded_decision_defined Q r i σ δ.val
  obtain ⟨t,gt,yes | no⟩ := G.meets_predicate good dGood (fun p hp => by
    obtain ⟨t,ht,ext,ok⟩ := bound i hi p hp
    exact ⟨t,ht,(orderReads _ ht _ hp).mpr ext,ok⟩)
  · obtain ⟨v,hv,supported⟩ := yes
    have hvδ := δ.ordinal.toIsTransitive.transitive _ hσ _ hv
    have checked := (reads _ (kpair_mem_iff.mpr ⟨hi,hvδ⟩)).mpr ⟨t,gt,supported⟩
    change j.toEmbedding (⟨i,v⟩ₖ : V) ∈ f at checked
    rw [j.map_kpair] at checked
    exact (IsFunction.unique checked edge) ▸ (j.mem_iff v σ).mpr hv
  · have checked : j.toEmbedding (⟨i,y⟩ₖ : V) ∈ f := by rw [j.map_kpair]; exact edge
    obtain ⟨p,gp,v,hv,sub,entry⟩ := (reads _ (kpair_mem_iff.mpr ⟨hi,hy⟩)).mp checked
    obtain ⟨u,gu,ut,up⟩ := G.directed gt gp
    have hu := G.condition _ gu
    exact (no _ hu ((orderReads _ hu _ (G.condition _ gt)).mp ut) _ hy
      ⟨v,hv,subset_trans sub ((orderReads _ hu _ (G.condition _ gp)).mp up),entry⟩).elim

end OpenTuring.SetTheory.Forcing
