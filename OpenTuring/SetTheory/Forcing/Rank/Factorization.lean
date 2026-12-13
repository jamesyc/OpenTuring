module
public import OpenTuring.SetTheory.Forcing.Rank.Factor
public import OpenTuring.SetTheory.Forcing.Rank.ValueMapsGeneric

public section

open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory
namespace OpenTuring.SetTheory.Forcing
open OpenTuring.SetTheory
open OpenTuring.SetTheory (MembershipEndEmbedding)
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] [Countable V]
variable {P Q op oq π p₁ q₁ : V}
variable (tQ : ∀ a ∈ Q, ∀ b ∈ Q, ∀ c ∈ Q, Refines oq a b → Refines oq b c → Refines oq a c)
variable (rQ : ∀ p ∈ Q, Refines oq p p) (H : GroundGeneric Q (Refines oq))
variable (inQ : q₁ ∈ Q) (topQ : ∀ p ∈ Q, Refines oq p q₁)
variable (tP : ∀ a ∈ P, ∀ b ∈ P, ∀ c ∈ P, Refines op a b → Refines op b c → Refines op a c)
variable (rP : ∀ p ∈ P, Refines op p p) (G : GroundGeneric P (Refines op))
variable (inP : p₁ ∈ P) (topP : ∀ p ∈ P, Refines op p p₁)
variable (pr : π ∈ Q ^ P)
variable (mono : ∀ p ∈ P, ∀ r ∈ P, Refines op r p → Refines oq (value π r) (value π p))
variable (lift : ∀ p ∈ P, ∀ q ∈ Q, Refines oq q (value π p) → ∃ r ∈ P, Refines op r p ∧ Refines oq (value π r) q)
variable (projects : ∀ q, H.holds q ↔ q ∈ Q ∧ ∃ p, G.holds p ∧ Refines oq (value π p) q)

omit [Countable V] in
/-- The full name quotient is isomorphic to the two successive generic
extensions, including over an externally ill-founded ground. The
isomorphism agrees with both checks on every original ground set. -/
theorem quotient_equiv_with_names :
    letI := generic_extension_zf tQ H rQ inQ topQ
    letI := generic_extension_zf tP G rP inP topP
    let h := check tQ H rQ q₁
    let S := quotientPoset tQ rQ H P π q₁
    have laws := quotient_order tQ rQ H inQ topQ tP rP G pr projects inP topP
    ∀ J : GroundGeneric S (Refines (h op)), (∀ z, J.holds z ↔ ∃ p, G.holds p ∧ z = h p) →
      ∃ e : GenericExtension laws.2.1 J laws.1 ≃ GenericExtension tP G rP,
      (∀ a b, a ∈ b ↔ e a ∈ e b) ∧
      (∀ x : V, e (check laws.2.1 J laws.1 (h p₁) (h x)) = check tP G rP p₁ x) ∧
      ∃ F : GenericExtension tP G rP,
        (∀ z, z ∈ F ↔ ∃ p, H.holds p ∧ z = check tP G rP p₁ p) ∧
        ∀ x : V, e (check laws.2.1 J laws.1 (h p₁) ((genericNameModel tQ H rQ).val x)) =
          nameValue F (check tP G rP p₁ x) := by
  let A := GenericExtension tP G rP
  let B := GenericExtension tQ H rQ
  letI := generic_extension_zf tP G rP inP topP
  letI := generic_extension_zf tQ H rQ inQ topQ
  let p := checkEmbedding tP G rP inP topP
  let h := checkEmbedding tQ H rQ inQ topQ
  have laws := quotient_order tQ rQ H inQ topQ tP rP G pr projects inP topP
  dsimp only
  intro J tail
  let C := GenericExtension laws.2.1 J laws.1
  letI := generic_extension_zf laws.2.1 J laws.1 laws.2.2.1 laws.2.2.2
  let k := checkEmbedding laws.2.1 J laws.1 laws.2.2.1 laws.2.2.2
  obtain ⟨F,filter⟩ := projected_filter_set tP G rP inP topP pr H projects
  let i := intermediateEmbedding tQ H rQ p filter
  have oldH (x : V) : i.toEmbedding (h.toEmbedding x) = p.toEmbedding x :=
    intermediateEmbedding_check tQ H rQ inQ topQ p filter x
  obtain ⟨U,full⟩ := generic_filter_set tP G rP p₁
  have tailIn (z : A) : z ∈ U ↔ ∃ a : B, J.holds a ∧ z = i.toEmbedding a := by
    rw [full]
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨h.toEmbedding x,(tail _).mpr ⟨x,hx,rfl⟩,(oldH x).symm⟩
    · rintro ⟨a,ha,rfl⟩
      obtain ⟨x,hx,rfl⟩ := (tail a).mp ha
      exact ⟨x,hx,oldH x⟩
  let e := intermediateEmbedding laws.2.1 J laws.1 i tailIn
  have oldJ (a : B) : e.toEmbedding (k.toEmbedding a) = i.toEmbedding a :=
    intermediateEmbedding_check laws.2.1 J laws.1 laws.2.2.1 laws.2.2.2 i tailIn a
  have old (x : V) : e.toEmbedding (k.toEmbedding (h.toEmbedding x)) = p.toEmbedding x := (oldJ _).trans (oldH x)
  obtain ⟨T,inT⟩ := generic_filter_set laws.2.1 J laws.1 (h.toEmbedding p₁)
  have mapsFilter : e.toEmbedding T = U := by
    apply mem_ext_iff.mpr
    intro z
    rw [e.mem_image_iff,tailIn]
    constructor
    · rintro ⟨t,ht,rfl⟩
      obtain ⟨a,ha,rfl⟩ := (inT t).mp ht
      exact ⟨a,ha,oldJ a⟩
    · rintro ⟨a,ha,rfl⟩
      exact ⟨k.toEmbedding a,(inT _).mpr ⟨a,ha,rfl⟩,(oldJ a).symm⟩
  have onto (z : A) : ∃ a : C, e.toEmbedding a = z := by
    obtain ⟨x,rfl⟩ := (genericNameModel tP G rP).onto z
    refine ⟨nameValue T (k.toEmbedding (h.toEmbedding x)),?_⟩
    rw [e.map_nameValue,mapsFilter,old]
    exact nameValue_generic tP G rP inP topP full x
  exact ⟨Equiv.ofBijective e.toEmbedding ⟨e.toEmbedding.injective,onto⟩,fun a b => (e.mem_iff a b).symm,old,F,filter,
    fun x => (oldJ _).trans (intermediateEmbedding_mk tQ H rQ p filter x)⟩

omit [Countable V] in
theorem quotient_equiv :
    letI := generic_extension_zf tQ H rQ inQ topQ
    let h := check tQ H rQ q₁
    let S := quotientPoset tQ rQ H P π q₁
    have laws := quotient_order tQ rQ H inQ topQ tP rP G pr projects inP topP
    ∀ J : GroundGeneric S (Refines (h op)), (∀ z, J.holds z ↔ ∃ p, G.holds p ∧ z = h p) →
      ∃ e : GenericExtension laws.2.1 J laws.1 ≃ GenericExtension tP G rP,
      (∀ a b, a ∈ b ↔ e a ∈ e b) ∧
      ∀ x : V, e (check laws.2.1 J laws.1 (h p₁) (h x)) = check tP G rP p₁ x := by
  dsimp only
  intro J reads
  obtain ⟨e,edges,checks,_⟩ := quotient_equiv_with_names tQ rQ H inQ topQ tP rP G inP topP pr projects J reads
  exact ⟨e,edges,checks⟩

include mono lift in
/-- The full name quotient is isomorphic to the two successive generic
extensions, including over an externally ill-founded ground. The
isomorphism agrees with both checks on every original ground set. -/
theorem factor_extension_with_names :
    letI := generic_extension_zf tQ H rQ inQ topQ
    letI := generic_extension_zf tP G rP inP topP
    let h := check tQ H rQ q₁
    let S := quotientPoset tQ rQ H P π q₁
    have laws := quotient_order tQ rQ H inQ topQ tP rP G pr projects inP topP
    ∃ J : GroundGeneric S (Refines (h op)), ∃ e : GenericExtension laws.2.1 J laws.1 ≃ GenericExtension tP G rP,
      (∀ a b, a ∈ b ↔ e a ∈ e b) ∧
      (∀ x : V, e (check laws.2.1 J laws.1 (h p₁) (h x)) = check tP G rP p₁ x) ∧
      ∃ F : GenericExtension tP G rP,
        (∀ z, z ∈ F ↔ ∃ p, H.holds p ∧ z = check tP G rP p₁ p) ∧
        ∀ x : V, e (check laws.2.1 J laws.1 (h p₁) ((genericNameModel tQ H rQ).val x)) =
          nameValue F (check tP G rP p₁ x) := by
  letI := generic_extension_zf tQ H rQ inQ topQ
  obtain ⟨J,reads⟩ := quotient_generic tQ rQ H inQ topQ tP rP G pr mono lift projects
  exact ⟨J,quotient_equiv_with_names tQ rQ H inQ topQ tP rP G inP topP pr projects J reads⟩

end OpenTuring.SetTheory.Forcing
