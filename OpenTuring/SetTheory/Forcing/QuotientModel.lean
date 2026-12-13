module
public import OpenTuring.SetTheory.Forcing.NameExtensionality
public import OpenTuring.SetTheory.Forcing.CheckEmbedding
public import OpenTuring.SetTheory.Forcing.NameComprehension

public section
namespace OpenTuring.SetTheory.Forcing
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {Q order : V}
variable (trans : ∀ a ∈ Q, ∀ b ∈ Q, ∀ c ∈ Q, Refines order a b → Refines order b c → Refines order a c)
variable (G : GroundGeneric Q (Refines order)) (refl : ∀ p ∈ Q, Refines order p p)

/-- The generic quotient realizes the ground name constructor and the
forcing translation for ordinary first-order formulas. -/
@[expose] def genericNameModel : NameModel Q order (GenericExtension trans G refl) where
  generic := G
  val := Quotient.mk _
  onto := Quotient.mk_surjective
  language := nameLanguage
  truth := name_quotient_truth trans G refl
  members := by
    intro z y
    induction z using Quotient.inductionOn with
    | h x =>
      change quotientMembership trans G refl (Quotient.mk _ x) (Quotient.mk _ y) ↔ ∃ b p, (⟨b,p⟩ₖ : V) ∈ y ∧ G.holds p ∧ Quotient.mk (nameSetoid trans G refl) b = Quotient.mk _ x
      rw [quotientMembership_mk,generic_member_entries trans G refl]
      constructor
      · rintro ⟨b,p,e,hp,eq⟩
        exact ⟨b,p,e.2,hp,Quotient.sound ((nameSetoid_rel_iff trans G refl b x).mpr (generic_equal_symm G eq))⟩
      · rintro ⟨b,p,e,hp,eq⟩
        exact ⟨b,p,⟨G.condition _ hp,e⟩,hp,generic_equal_symm G ((nameSetoid_rel_iff trans G refl b x).mp (Quotient.exact eq))⟩

theorem generic_extension_extensional (a b : GenericExtension trans G refl)
    (equal : ∀ x : GenericExtension trans G refl, x ∈ a ↔ x ∈ b) : a = b := by
  induction a using Quotient.inductionOn with
  | h u =>
    induction b using Quotient.inductionOn with
    | h v =>
      apply Quotient.sound
      apply (nameSetoid_rel_iff trans G refl u v).mpr
      apply generic_extensional refl trans G
      intro x
      exact (quotientMembership_mk trans G refl x u).symm.trans
        ((equal (Quotient.mk _ x)).trans (quotientMembership_mk trans G refl x v))

end OpenTuring.SetTheory.Forcing
