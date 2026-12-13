module
public import OpenTuring.Theory.I0.Iteration.Choice.ChoiceForcingWidthRegularCounting
public import OpenTuring.Theory.I0.Iteration.Choice.ChoiceForcingWidthRegularCover
public import OpenTuring.Theory.I0.Iteration.Choice.ChoiceForcingWidthRegularLimit

public section

open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory.Choice (compose_onto subset_retraction)

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.SetTheory.Forcing
open OpenTuring.Theory.I0.Iteration
open OpenTuring.SetTheory (MembershipEndEmbedding)
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.OrdinalChoice OpenTuring.Theory.I0.Iteration
open OpenTuring.SetTheory.Rank (cumulativeLevel)
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {Q order one : V}
variable (tr : ∀ a ∈ Q, ∀ b ∈ Q, ∀ c ∈ Q, Refines order a b → Refines order b c → Refines order a c)
variable (G : GroundGeneric Q (Refines order)) (re : ∀ p ∈ Q, Refines order p p)
variable (inQ : one ∈ Q) (top : ∀ p ∈ Q, Refines order p one)

/-- Small initial forcing preserves the old successor of a limit of
inaccessibles as the successor in its own generic extension. -/
theorem small_preserves_successor (γ μ : Ordinal V) (less : μ < γ) (big : Iteration.Inaccessible μ.val)
    (small : Q ∈ cumulativeLevel μ.val)
    (supply : ∀ a : Ordinal V, a < γ → ∃ ν : Ordinal V, a < ν ∧ ν < γ ∧ Iteration.Inaccessible ν.val) :
    letI := generic_extension_zf tr G re inQ top
    CarrierTheta (check tr G re one γ.val) (check tr G re one (Iteration.successorCardinal γ.val)) := by
  letI := generic_extension_zf tr G re inQ top
  let j := checkEmbedding tr G re inQ top
  let θ := Iteration.successorCardinal γ.val
  have least := Iteration.successorCardinal_spec γ.val
  have zero : (0 : V) ∈ μ.val := μ.ordinal.toIsTransitive.transitive _ big.2.1 _ empty_mem_ω
  have γpos : (0 : V) ∈ γ.val := γ.ordinal.toIsTransitive.transitive _ less _ zero
  have θpos : (0 : V) ∈ θ := least.1.toIsTransitive.transitive _ (Iteration.ordinal_lt_successorCardinal γ) _ γpos
  refine ⟨j.map_ordinal θ least.1,?_,?_⟩
  · rintro (empty | surj)
    · have mapped : check tr G re one (0 : V) ∈ check tr G re one (Iteration.successorCardinal γ.val) :=
        (j.mem_iff _ _).mpr θpos
      exact not_mem_empty (empty ▸ mapped)
    obtain ⟨g,gg,gonto⟩ := generic_surjection_bound tr G re inQ top γ.val least.1.toOrdinal θpos surj
    obtain ⟨f,ff,fo⟩ := compress_small_factor γ.val Q μ least.1.toOrdinal big small θpos gg gonto
    obtain ⟨c,cf,co⟩ := limit_square_chart γ γpos supply
    have sub : γ.val ×ˢ μ.val ⊆ γ.val ×ˢ γ.val := by
      intro z hz
      obtain ⟨x,hx,y,hy,rfl⟩ := mem_prod_iff.mp hz
      exact kpair_mem_iff.mpr ⟨hx,γ.ordinal.toIsTransitive.transitive _ less _ hy⟩
    obtain ⟨p,pf,po⟩ := subset_retraction sub ⟨(⟨(0 : V),(0 : V)⟩ₖ : V),kpair_mem_iff.mpr ⟨γpos,zero⟩⟩
    have both := compose_function cf pf
    exact least.2.1 (.inr ⟨_,compose_function both ff,compose_onto ff (compose_onto pf co po) fo⟩)
  · intro β hβ
    obtain ⟨b,hb,rfl⟩ := (j.mem_image β θ).mp hβ
    rcases least.2.2 b hb with rfl | ⟨f,ff,onto⟩
    · exact .inl j.map_empty
    · exact .inr ⟨_,j.map_function ff,j.map_onto ff onto⟩

theorem small_stage_bounds (γ μ α : Ordinal V) (less : μ < γ) (index : α < γ)
    (big : Iteration.Inaccessible μ.val) (small : Q ∈ cumulativeLevel μ.val)
    (supply : ∀ a : Ordinal V, a < γ → ∃ ν : Ordinal V, a < ν ∧ ν < γ ∧ Iteration.Inaccessible ν.val)
    (dc : letI := generic_extension_zf tr G re inQ top; HistoryChoice (check tr G re one α.val)) :
    letI := generic_extension_zf tr G re inQ top
    ∀ f ∈ (check tr G re one (Iteration.successorCardinal γ.val)) ^ (check tr G re one α.val),
      ∃ b ∈ check tr G re one (Iteration.successorCardinal γ.val), range f ⊆ b := by
  letI := generic_extension_zf tr G re inQ top
  let j := checkEmbedding tr G re inQ top
  let a := (j.map_ordinal α.val α.ordinal).toOrdinal
  have least := small_preserves_successor tr G re inQ top γ μ less big small supply
  have naturals : (ω : V) ⊆ γ.val := γ.ordinal.toIsTransitive.transitive _ (γ.ordinal.toIsTransitive.transitive _ less _ big.2.1)
  have zero := naturals _ empty_mem_ω
  have left := (j.mem_iff _ _).mpr zero
  have right := (j.mem_iff _ _).mpr (naturals (1 : V) (by simp))
  obtain ⟨c,cf,co⟩ := limit_square_chart γ zero supply
  have paired := j.map_function cf
  have onto := j.map_onto cf co
  rw [j.map_product] at paired onto
  have sub : a.val ⊆ j.toEmbedding γ.val := j.map_subset (γ.ordinal.toIsTransitive.transitive _ index)
  exact fun f ff => theta_bounds_lengths least left right (fun h => SetTheory.one_ne_zero (j.toEmbedding.injective h))
    paired onto a sub dc a le_rfl ff

end OpenTuring.SetTheory.Forcing
