module
public import OpenTuring.Theory.I0.Iteration.Forcing.Rank.Fusion

public section

open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.SetTheory.Forcing.Iteration
open OpenTuring.Theory.I0.Iteration
open OpenTuring.SetTheory (MembershipEndEmbedding)
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.OrdinalChoice
open OpenTuring.SetTheory.Rank (cumulativeLevel)

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] [Countable V]
variable {Q o one : V} (trans : ∀ a ∈ Q, ∀ b ∈ Q, ∀ c ∈ Q, Refines o a b → Refines o b c → Refines o a c)
variable (refl : ∀ p ∈ Q, Refines o p p) (inQ : one ∈ Q) (top : ∀ p ∈ Q, Refines o p one)

/-- The exact hypotheses used to bound unions at one collapse width
as computed by the initial forcing. -/
@[expose] def AdmitsUnions (δ α : Ordinal V) : Prop :=
  RegularLength δ.val ∧ (0 : V) ∈ δ.val ∧ α < δ ∧ HistoryChoice α.val

/-- Given a common strengthening of the prefixes, the literal union of
the next coordinate names extends each original condition. Both the
union and the proof that it fits the name bound are in the ground. -/
theorem fuse_successor (α γ : Ordinal V) (δ p s : V) (hp : p ∈ Q) {B : V} (fn : s ∈ B ^ α.val) (prev : V → V)
    (room : ∀ H : GroundGeneric Q (Refines o), H.holds p →
      letI := generic_extension_zf trans H refl inQ top
      let j := checkEmbedding trans H refl inQ top
      AdmitsUnions (j.map_ordinal γ.val γ.ordinal).toOrdinal (j.map_ordinal α.val α.ordinal).toOrdinal)
    (level : let A := rankLevyName Q o one γ.val δ
      ∀ k ∈ α.val, (⟨prev k,value s k⟩ₖ : V) ∈ successorPoset Q o A)
    (below : ∀ k ∈ α.val, Refines o p (prev k))
    (chain : let A := rankLevyName Q o one γ.val δ
      ∀ i ∈ α.val, ∀ k ∈ i, Refines (successorOrder Q o A) (⟨prev i,value s i⟩ₖ : V) (⟨prev k,value s k⟩ₖ : V)) :
    let A := rankLevyName Q o one γ.val δ
    let v := (⟨p,⋃ˢ range s⟩ₖ : V)
    v ∈ successorPoset Q o A ∧ ∀ k ∈ α.val, Refines (successorOrder Q o A) v (⟨prev k,value s k⟩ₖ : V) := by
  let A := rankLevyName Q o one γ.val δ
  have parts (k : V) (hk : k ∈ α.val) := (successorPoset_reads Q o A _ _).mp (level k hk)
  have pool : ⋃ˢ range s ∈ ℘ (nameEntries Q A) := by
    apply mem_power_iff.mpr
    intro z hz
    obtain ⟨b,hb,inside⟩ := mem_sUnion_iff.mp hz
    obtain ⟨k,entry⟩ := mem_range_iff.mp hb
    letI := IsFunction.of_mem fn
    exact (mem_power_iff.mp (parts k (mem_of_mem_functions fn entry).1).2.1) z ((value_of_entry entry).symm ▸ inside)
  have valid : (⟨p,⋃ˢ range s⟩ₖ : V) ∈ successorPoset Q o A := by
    apply (successorPoset_reads Q o A _ _).mpr
    refine ⟨hp,pool,(below_iff_every_generic trans refl hp _ _).mpr ?_⟩
    intro H active
    letI := generic_extension_zf trans H refl inQ top
    let j := checkEmbedding trans H refl inQ top
    let N := genericNameModel trans H refl
    let θ := (j.map_ordinal γ.val γ.ordinal).toOrdinal
    let X := cumulativeLevel (j.toEmbedding δ)
    have named : N.val A = levy θ.val X := rank_levy_name trans refl inQ top γ.val δ H
    have earlier (k : V) (hk : k ∈ α.val) := H.weakens active (parts k hk).1 (below k hk)
    change N.val (⋃ˢ range s) ∈ N.val A
    rw [named]
    apply levy_union_name trans refl H inQ top α fn θ X
    obtain ⟨reg,pos,lt,dc⟩ := room H active
    refine ⟨reg,pos,lt,dc,fun i hi => ?_,fun i hi k hk => ?_⟩
    · change N.val (value s i) ∈ levy θ.val X
      rw [← named]
      simpa only [kpair.π₂_kpair] using successor_value_mem trans refl H (level i hi) (by simpa only [kpair.π₁_kpair] using earlier i hi)
    · have before := α.ordinal.toIsTransitive.transitive i hi k hk
      have law := ((successorOrder_reads trans refl inQ top (level i hi) (level k before)).mp (chain i hi k hk)).2
      simpa only [kpair.π₂_kpair] using law H (by simpa only [kpair.π₁_kpair] using earlier i hi)
  refine ⟨valid,fun k hk => (successorOrder_reads trans refl inQ top valid (level k hk)).mpr ?_⟩
  simp only [kpair.π₁_kpair,kpair.π₂_kpair]
  exact ⟨below k hk,fun H _ z hz => ((genericNameModel trans H refl).mem_union_names fn z).mpr ⟨k,hk,hz⟩⟩

end OpenTuring.SetTheory.Forcing.Iteration
