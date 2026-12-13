module
public import OpenTuring.SetTheory.Forcing.Rank.ValueMapsGeneric

@[expose] public section

open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory.Graphs (function_value_entry)

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.SetTheory.Forcing
open OpenTuring.SetTheory
open OpenTuring.SetTheory (MembershipEndEmbedding)
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Graphs
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {P Q op oq π : V}

/-- An onto ground map that preserves and reflects the order takes a
generic filter to its exact image, including on preorders with equivalent
conditions. A bijective forcing isomorphism is a special case. -/
theorem orderIso_generic (G : GroundGeneric P (Refines op)) (fn : π ∈ Q ^ P) (onto : range π = Q)
    (reflects : ∀ a ∈ P, ∀ b ∈ P, Refines op a b ↔ Refines oq (value π a) (value π b))
    (rQ : ∀ q ∈ Q, Refines oq q q)
    (tQ : ∀ a ∈ Q, ∀ b ∈ Q, ∀ c ∈ Q, Refines oq a b → Refines oq b c → Refines oq a c) :
    ∃ H : GroundGeneric Q (Refines oq), ∀ q, H.holds q ↔ ∃ p, G.holds p ∧ value π p = q := by
  let := IsFunction.of_mem fn
  have preimage {q : V} (hq : q ∈ Q) : ∃ b ∈ P, value π b = q := by
    obtain ⟨b,edge⟩ := mem_range_iff.mp (onto.symm ▸ hq)
    exact ⟨b,(mem_of_mem_functions fn edge).1,value_of_entry edge⟩
  obtain ⟨H,law⟩ := G.project fn rQ tQ
    (fun p hp r hr refined => (reflects r hr p hp).mp refined)
    (fun p hp q hq qp => by
      obtain ⟨b,hb,rfl⟩ := preimage hq
      exact ⟨b,hb,(reflects b hb p hp).mpr qp,rQ _ hq⟩)
  refine ⟨H,fun q => (law q).trans ⟨?_,?_⟩⟩
  · rintro ⟨hq,p,hp,strong⟩
    obtain ⟨b,hb,rfl⟩ := preimage hq
    exact ⟨b,G.weakens hp hb ((reflects p (G.condition _ hp) b hb).mpr strong),rfl⟩
  · rintro ⟨p,hp,rfl⟩
    have hq := (mem_of_mem_functions fn (function_value_entry fn (G.condition _ hp))).2
    exact ⟨hq,p,hp,rQ _ hq⟩

variable (G : GroundGeneric P (Refines op)) (H : GroundGeneric Q (Refines oq))
variable (fn : π ∈ Q ^ P)
variable (reflects : ∀ a ∈ P, ∀ b ∈ P, Refines op a b ↔ Refines oq (value π a) (value π b))
variable (image : ∀ q, H.holds q ↔ ∃ p, G.holds p ∧ value π p = q)

include reflects image fn in
private theorem generic_preimage (rQ : ∀ q ∈ Q, Refines oq q q) {p : V} (hp : p ∈ P) : H.holds (value π p) ↔ G.holds p := by
  constructor
  · intro hit
    obtain ⟨b,hb,same⟩ := (image _).mp hit
    have hq := (mem_of_mem_functions fn (function_value_entry fn hp)).2
    have refines : Refines oq (value π b) (value π p) := by rw [same]; exact rQ _ hq
    exact G.weakens hb hp ((reflects b (G.condition _ hb) p hp).mpr refines)
  · exact fun hit => (image _).mpr ⟨p,hit,rfl⟩

variable {p₁ q₁ : V}
variable (tP : ∀ a ∈ P, ∀ b ∈ P, ∀ c ∈ P, Refines op a b → Refines op b c → Refines op a c)
variable (rP : ∀ p ∈ P, Refines op p p) (inP : p₁ ∈ P) (topP : ∀ p ∈ P, Refines op p p₁)
variable (tQ : ∀ a ∈ Q, ∀ b ∈ Q, ∀ c ∈ Q, Refines oq a b → Refines oq b c → Refines oq a c)
variable (rQ : ∀ q ∈ Q, Refines oq q q) (inQ : q₁ ∈ Q) (topQ : ∀ q ∈ Q, Refines oq q q₁)

include fn inQ topQ in
/-- The recovered filter is a set in the projected extension: take the
preimage of its internal generic filter under the checked map. -/
private theorem preimage_filter_set (recovers : ∀ p ∈ P, G.holds p ↔ H.holds (value π p)) :
    ∃ U : GenericExtension tQ H rQ, ∀ z, z ∈ U ↔ ∃ p : V, G.holds p ∧ z = check tQ H rQ q₁ p := by
  let := generic_extension_zf tQ H rQ inQ topQ
  let B := GenericExtension tQ H rQ
  let j := checkEmbedding tQ H rQ inQ topQ
  let f := j.toEmbedding
  obtain ⟨F,reads⟩ := generic_filter_set tQ H rQ q₁
  let use (z : B) := ∃ y ∈ F, (⟨z,y⟩ₖ : B) ∈ f π
  have defPre (T graph : B) : ℒₛₑₜ-predicate[B] (fun z => ∃ y ∈ T, (⟨z,y⟩ₖ : B) ∈ graph) := by definability
  have d : ℒₛₑₜ-predicate[B] use := defPre F (f π)
  refine ⟨sep (f P) use d,fun z => mem_sep_iff.trans ⟨?_,?_⟩⟩
  · rintro ⟨hz,y,hy,hit⟩
    obtain ⟨p,hp,rfl⟩ := (j.mem_image_iff z P).mp hz
    obtain ⟨q,hq,rfl⟩ := (reads y).mp hy
    let := IsFunction.of_mem fn
    have e := (j.edge_iff π p q).mp hit
    have back : H.holds (value π p) := (value_of_entry e).symm ▸ hq
    exact ⟨p,(recovers p hp).mpr back,rfl⟩
  · rintro ⟨p,hp,rfl⟩
    have inside := G.condition _ hp
    exact ⟨(j.mem_iff p P).mpr inside,f (value π p),(reads _).mpr ⟨_,(recovers p inside).mp hp,rfl⟩,
      (j.edge_iff π p _).mpr (function_value_entry fn inside)⟩

include fn inP topP inQ topQ in
/-- A projection with recoverable generic makes the two concrete
name quotients isomorphic over all ground checks. The full forcing
order need not be reflected by the projection. -/
theorem recoverable_projection_equiv
    (projects : ∀ q, H.holds q ↔ q ∈ Q ∧ ∃ p, G.holds p ∧ Refines oq (value π p) q)
    (recovers : ∀ p ∈ P, G.holds p ↔ H.holds (value π p)) :
    ∃ e : GenericExtension tP G rP ≃ GenericExtension tQ H rQ,
      (∀ a b, a ∈ b ↔ e a ∈ e b) ∧ ∀ x : V, e (check tP G rP p₁ x) = check tQ H rQ q₁ x := by
  let A := GenericExtension tP G rP
  let B := GenericExtension tQ H rQ
  let := generic_extension_zf tP G rP inP topP
  let := generic_extension_zf tQ H rQ inQ topQ
  let a := checkEmbedding tP G rP inP topP
  let b := checkEmbedding tQ H rQ inQ topQ
  obtain ⟨F,filter⟩ := projected_filter_set tP G rP inP topP fn H projects
  let j := intermediateEmbedding tQ H rQ a filter
  have old (x : V) : j.toEmbedding (b.toEmbedding x) = a.toEmbedding x :=
    intermediateEmbedding_check tQ H rQ inQ topQ a filter x
  obtain ⟨U,full⟩ := generic_filter_set tP G rP p₁
  obtain ⟨T,inT⟩ := preimage_filter_set G H fn tQ rQ inQ topQ recovers
  have filterImage : j.toEmbedding T = U := by
    apply mem_ext_iff.mpr
    intro z
    rw [j.mem_image_iff,full]
    constructor
    · rintro ⟨y,hy,rfl⟩
      obtain ⟨p,hp,rfl⟩ := (inT y).mp hy
      exact ⟨p,hp,old p⟩
    · rintro ⟨p,hp,rfl⟩
      exact ⟨b.toEmbedding p,(inT _).mpr ⟨p,hp,rfl⟩,(old p).symm⟩
  have onto : Function.Surjective j.toEmbedding := by
    intro z
    obtain ⟨x,rfl⟩ := (genericNameModel tP G rP).onto z
    refine ⟨nameValue T (b.toEmbedding x),?_⟩
    rw [j.map_nameValue,filterImage,old]
    exact nameValue_generic tP G rP inP topP full x
  let E : B ≃ A := Equiv.ofBijective j.toEmbedding ⟨j.toEmbedding.injective,onto⟩
  refine ⟨E.symm,fun u v => ?_,fun x => E.symm_apply_eq.mpr (old x).symm⟩
  have preserved : E (E.symm u) ∈ E (E.symm v) ↔ E.symm u ∈ E.symm v := j.mem_iff _ _
  simpa only [Equiv.apply_symm_apply] using preserved

include reflects fn inP topP inQ topQ in
theorem orderIso_extensions (onto : range π = Q) :
    ∃ H : GroundGeneric Q (Refines oq), (∀ q, H.holds q ↔ ∃ p, G.holds p ∧ value π p = q) ∧
      ∃ e : GenericExtension tP G rP ≃ GenericExtension tQ H rQ,
        (∀ a b, a ∈ b ↔ e a ∈ e b) ∧ ∀ x : V, e (check tP G rP p₁ x) = check tQ H rQ q₁ x := by
  obtain ⟨H,exactImage⟩ := orderIso_generic G fn onto reflects rQ tQ
  have projects (q : V) : H.holds q ↔ q ∈ Q ∧ ∃ p, G.holds p ∧ Refines oq (value π p) q := by
    constructor
    · intro hq
      obtain ⟨p,hp,rfl⟩ := (exactImage q).mp hq
      exact ⟨H.condition _ hq,p,hp,rQ _ (H.condition _ hq)⟩
    · rintro ⟨hq,p,hp,pq⟩
      exact H.weakens ((exactImage _).mpr ⟨p,hp,rfl⟩) hq pq
  have backward (p : V) (hp : p ∈ P) := (generic_preimage G H fn reflects exactImage rQ hp).symm
  exact ⟨H,exactImage,recoverable_projection_equiv G H fn tP rP inP topP tQ rQ inQ topQ projects backward⟩

end OpenTuring.SetTheory.Forcing
