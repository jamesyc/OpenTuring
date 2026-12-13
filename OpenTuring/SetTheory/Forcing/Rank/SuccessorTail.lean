module
public import OpenTuring.SetTheory.Forcing.Rank.Successor

public section

open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory.Graphs (function_value_entry)

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.SetTheory.Forcing
open OpenTuring.SetTheory
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Graphs
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] [Countable V]
variable {Q o A one π : V}
variable (trans : ∀ a ∈ Q, ∀ b ∈ Q, ∀ c ∈ Q, Refines o a b → Refines o b c → Refines o a c)
variable (refl : ∀ p ∈ Q, Refines o p p) (H : GroundGeneric Q (Refines o))
variable (topIn : one ∈ Q) (top : ∀ p ∈ Q, Refines o p one)

/-- The quotient of the successor order projects onto the actual iterand
of the initial extension by evaluating the second coordinate of a pair. -/
theorem successor_tail_projection (first : ∀ u ∈ successorPoset Q o A, value π u = kpair.π₁ u) :
    letI := generic_extension_zf trans H refl topIn top
    let S := quotientPoset trans refl H (successorPoset Q o A) π one
    let ord := check trans H refl one (successorOrder Q o A)
    let N := genericNameModel trans H refl
    ∃ σ ∈ N.val A ^ S,
      (∀ u ∈ successorPoset Q o A, H.holds (kpair.π₁ u) →
        value σ (check trans H refl one u) = N.val (kpair.π₂ u)) ∧
      (∀ u ∈ S, ∀ v ∈ S, Refines ord v u → Refines (extensionOrder (N.val A)) (value σ v) (value σ u)) ∧
      ∀ u ∈ S, ∀ z ∈ N.val A, Refines (extensionOrder (N.val A)) z (value σ u) →
        ∃ v ∈ S, Refines ord v u ∧ value σ v = z := by
  let M := GenericExtension trans H refl
  letI := generic_extension_zf trans H refl topIn top
  let j := checkEmbedding trans H refl topIn top
  let P := successorPoset Q o A
  let O := successorOrder Q o A
  let N := genericNameModel trans H refl
  let S := quotientPoset trans refl H P π one
  obtain ⟨F,filter⟩ := generic_filter_set trans H refl one
  let read (u : M) := nameValue F (kpair.π₂ u)
  have d : ℒₛₑₜ-function₁[M] read :=
    DefinableFunction₁.comp (F := nameValue F) (hF := nameValue_definable F) (DefinableFunction₁.comp (F := kpair.π₂) (DefinableFunction.projection 0))
  let σ := functionGraphOver S read d
  have inS (u : M) : u ∈ S ↔ ∃ a ∈ P, H.holds (kpair.π₁ a) ∧ u = j.toEmbedding a := by
    rw [quotientPoset_reads]
    exact exists_congr fun a => and_congr_right fun h => by rw [first a h]; rfl
  have reads (a : V) : read (j.toEmbedding a) = N.val (kpair.π₂ a) := by
    change nameValue F (kpair.π₂ (j.toEmbedding a)) = _
    rw [← j.map_pi2]
    exact nameValue_generic trans H refl topIn top filter _
  have fn : σ ∈ N.val A ^ S := by
    apply functionGraphOver_function
    intro u hu
    obtain ⟨a,ha,hh,rfl⟩ := (inS u).mp hu
    rw [reads a]
    exact successor_value_mem trans refl H ha hh
  letI := IsFunction.of_mem fn
  have atS {u : M} (hu : u ∈ S) : value σ u = read u :=
    value_of_entry ((functionGraphOver_apply _ _ _ _ _).mpr ⟨hu,rfl⟩)
  have atOld (a : V) (ha : a ∈ P) (hh : H.holds (kpair.π₁ a)) :=
    (atS ((inS _).mpr ⟨a,ha,hh,rfl⟩)).trans (reads a)
  refine ⟨σ,fn,atOld,?_,?_⟩
  · intro u hu v hv below
    obtain ⟨a,ha,ah,rfl⟩ := (inS u).mp hu
    obtain ⟨b,hb,bh,rfl⟩ := (inS v).mp hv
    rw [atOld a ha ah,atOld b hb bh]
    have old := (j.edge_iff O b a).mp below
    exact extensionOrder_iff.mpr ⟨successor_value_mem trans refl H hb bh,successor_value_mem trans refl H ha ah,
      ((successorOrder_reads trans refl topIn top hb ha).mp old).2 H bh⟩
  · intro u hu z hz below
    obtain ⟨a,ha,ah,rfl⟩ := (inS u).mp hu
    obtain ⟨v,hv,hh,extend,eq⟩ := successor_lift_value trans refl topIn top H ha ah z hz
      (atOld a ha ah ▸ (extensionOrder_iff.mp below).2.2)
    exact ⟨j.toEmbedding v,(inS _).mpr ⟨v,hv,hh,rfl⟩,(j.edge_iff O v a).mpr extend,(atOld v hv hh).trans eq⟩

/-- A generic for the quotient therefore yields a generic for the
named iterand, including the dense sets new in the initial extension. -/
theorem successor_iterand_presentation
    (first : ∀ u ∈ successorPoset Q o A, value π u = kpair.π₁ u) :
    letI := generic_extension_zf trans H refl topIn top
    let S := quotientPoset trans refl H (successorPoset Q o A) π one
    let ord := check trans H refl one (successorOrder Q o A)
    let N := genericNameModel trans H refl
    ∀ J : GroundGeneric S (Refines ord),
      ∃ σ ∈ N.val A ^ S, (∀ a ∈ successorPoset Q o A, H.holds (kpair.π₁ a) →
        value σ (check trans H refl one a) = N.val (kpair.π₂ a)) ∧
      ∃ K : GroundGeneric (N.val A) (Refines (extensionOrder (N.val A))),
        (∀ z, K.holds z ↔ z ∈ N.val A ∧ ∃ p, J.holds p ∧ Refines (extensionOrder (N.val A)) (value σ p) z) ∧ ∀ z,
        K.holds z ↔ z ∈ N.val A ∧ ∃ a ∈ successorPoset Q o A,
          J.holds (check trans H refl one a) ∧ z ⊆ N.val (kpair.π₂ a) := by
  letI := generic_extension_zf trans H refl topIn top
  let N := genericNameModel trans H refl
  let S := quotientPoset trans refl H (successorPoset Q o A) π one
  dsimp only
  intro J
  obtain ⟨σ,fn,reads,mono,lift⟩ := successor_tail_projection trans refl H topIn top first
  obtain ⟨K,chosen⟩ := J.project fn (extensionOrder_refl (N.val A)) (extensionOrder_trans _) mono
    fun p hp z hz below => by
      obtain ⟨v,hv,stronger,exactValue⟩ := lift p hp z hz below
      exact ⟨v,hv,stronger,exactValue.symm ▸ extensionOrder_refl (N.val A) z hz⟩
  refine ⟨σ,fn,reads,K,chosen,fun z => (chosen z).trans (and_congr_right fun hz => ?_)⟩
  constructor
  · rintro ⟨u,hu,below⟩
    obtain ⟨a,ha,hh,rfl⟩ := (quotientPoset_reads trans refl H _ π one u).mp (J.condition u hu)
    rw [first a ha] at hh
    exact ⟨a,ha,hu,reads a ha hh ▸ (extensionOrder_iff.mp below).2.2⟩
  · rintro ⟨a,ha,hj,sub⟩
    let j := checkEmbedding trans H refl topIn top
    obtain ⟨b,hb,hh,same⟩ := (quotientPoset_reads trans refl H _ π one _).mp (J.condition _ hj)
    have ab : a = b := j.toEmbedding.injective same
    subst b
    rw [first a ha] at hh
    exact ⟨_,hj,extensionOrder_iff.mpr ⟨(mem_of_mem_functions fn (function_value_entry fn (J.condition _ hj))).2,hz,(reads a ha hh).symm ▸ sub⟩⟩

/-- A generic for the quotient therefore yields a generic for the
named iterand, including the dense sets new in the initial extension. -/
theorem successor_iterand_generic
    (first : ∀ u ∈ successorPoset Q o A, value π u = kpair.π₁ u) :
    letI := generic_extension_zf trans H refl topIn top
    let S := quotientPoset trans refl H (successorPoset Q o A) π one
    let ord := check trans H refl one (successorOrder Q o A)
    let N := genericNameModel trans H refl
    ∀ J : GroundGeneric S (Refines ord),
      ∃ K : GroundGeneric (N.val A) (Refines (extensionOrder (N.val A))), ∀ z,
        K.holds z ↔ z ∈ N.val A ∧ ∃ a ∈ successorPoset Q o A,
          J.holds (check trans H refl one a) ∧ z ⊆ N.val (kpair.π₂ a) := by
  letI := generic_extension_zf trans H refl topIn top
  dsimp only
  intro J
  obtain ⟨_,_,_,K,_,filter⟩ := successor_iterand_presentation trans refl H topIn top first J
  exact ⟨K,filter⟩

end OpenTuring.SetTheory.Forcing
