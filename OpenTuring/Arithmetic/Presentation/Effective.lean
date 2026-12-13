module
public import OpenTuring.Arithmetic.Presentation.Certified
public import OpenTuring.Arithmetic.Presentation.EnumeratedTheory
@[expose] public section

namespace OpenTuring.Arithmetic

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping FFL.Entailment
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

/-- A chosen Σ₁ enumeration of the axioms of a first-order theory in an effective language.
Its correctness concerns standard sentence codes. -/
structure EffectivePresentation {L : Language} [L.Encodable] [L.LORDefinable] (T : Theory L) where
  enumeration : 𝚺ᴬ₁.Semisentence 1
  correct : ∀ p : FFL.FirstOrder.Sentence L, p ∈ T ↔ enumeration.val.Evalb ![(⌜p⌝ : Nat)]

namespace EffectivePresentation

variable {L : Language} [L.Encodable] [L.LORDefinable] {T : Theory L} (P : EffectivePresentation T)

/-- Reuse the positive half of an existing Δ₁ definition. This needs a
definition of the axiom set, even though the theory itself is just a predicate. -/
noncomputable def ofDeltaOne (T : Theory L) [T.Δ₁] : EffectivePresentation T where
  enumeration := T.Δ₁ch.sigma
  correct p := by
    rw [Bounding.HierarchySymbol.Semiformula.val_sigma]
    exact (Δ₁Class.mem_iff' (T := T) (V := Nat) (φ := p)).symm

noncomputable abbrev certificates := Craig.CertificateCheck.ofEnumeration P.enumeration

noncomputable abbrev padded := Craig.Language.paddedTheory L P.certificates

theorem certified (p : FFL.FirstOrder.Sentence L) : p ∈ T ↔
    ∃ n : Nat, P.certificates.formula.val.Evalb ![(⌜p⌝ : Nat), n] :=
  (P.correct p).trans (Craig.certified_iff P.enumeration _)

/-- Enumeration is one source of certificates. A direct proof checker can
instead instantiate the certificate interface without re-encoding evidence. -/
noncomputable def toCertified : CertifiedPresentation T := ⟨P.certificates, P.certified⟩

theorem proves_axiom {p : FFL.FirstOrder.Sentence L} (hp : p ∈ T) : P.padded ⊢ p :=
  P.toCertified.proves_axiom hp

theorem models_iff (V : Type*) [Tarski.Structure L V] [Nonempty V] :
    V↓[L] ⊧* P.padded ↔ V↓[L] ⊧* T :=
  P.toCertified.models_iff V

theorem original_le_padded : T ⪯ P.padded := P.toCertified.original_le_padded

theorem padded_le_original : P.padded ⪯ T := P.toCertified.padded_le_original

theorem padded_derives_iff (p : FFL.FirstOrder.Sentence L) : P.padded ⊢ p ↔ T ⊢ p :=
  P.toCertified.padded_derives_iff p

theorem derives_iff (Q : EffectivePresentation T) (p : FFL.FirstOrder.Sentence L) :
    P.padded ⊢ p ↔ Q.padded ⊢ p :=
  P.toCertified.derives_iff Q.toCertified p

end EffectivePresentation
end OpenTuring.Arithmetic
