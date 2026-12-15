module

public import OpenTuring.Arithmetic.Presentation.Effective
public import OpenTuring.Logic.AxiomSet

/-! Optional extension of presented theories. The new checker tags witnesses
without changing either input checker. Its evaluation laws hold inside IΣ₁
models; the correspondence with the supplied theories is on standard sentences. -/
@[expose] public section
namespace OpenTuring.Arithmetic

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open OpenTuring.Logic

namespace Craig.CertificateCheck

/-- Only the designated code with the empty certificate is accepted. -/
def singleCode (n : Nat) : CertificateCheck where
  formula := .mkDelta (.mkSigma “code stamp. code = ↑n ∧ stamp = 0”)
                      (.mkPi “code stamp. code = ↑n ∧ stamp = 0”)
  proper _ _ _ := by intro v; rfl

/-- A stamp is a Foundation pair of a branch tag and the original witness.
The bounded search keeps both halves of the checker at their original level. -/
def tagged (left right : CertificateCheck) : CertificateCheck where
  formula := .mkDelta
    (.mkSigma “code stamp. ∃ w <⁺ stamp,
      (!pairDef stamp 0 w ∧ !left.formula.sigma code w) ∨
      (!pairDef stamp 1 w ∧ !right.formula.sigma code w)”)
    (.mkPi “code stamp. ∃ w <⁺ stamp,
      (!pairDef stamp 0 w ∧ !left.formula.pi code w) ∨
      (!pairDef stamp 1 w ∧ !right.formula.pi code w)”)
  proper V _ _ := by
    intro v
    have l (s w : V) : left.formula.pi.val.Evalb ![s,w] ↔ left.formula.val.Evalb ![s,w] :=
      (left.proper V).iff' _
    have r (s w : V) : right.formula.pi.val.Evalb ![s,w] ↔ right.formula.val.Evalb ![s,w] :=
      (right.proper V).iff' _
    simp [Bounding.HierarchySymbol.Semiformula.val_sigma, l, r]

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

theorem singleCode_eval (n : Nat) (code stamp : V) :
    (singleCode n).formula.val.Evalb ![code,stamp] ↔ code = (n : V) ∧ stamp = 0 := by
  simp [singleCode, numeral_eq_natCast]

variable (left right : CertificateCheck)

theorem tagged_eval (code tag witness : V) :
    (tagged left right).formula.val.Evalb ![code,⟪tag,witness⟫] ↔
      (tag = 0 ∧ left.formula.val.Evalb ![code,witness]) ∨
      (tag = 1 ∧ right.formula.val.Evalb ![code,witness]) := by
  simp [tagged, Bounding.HierarchySymbol.Semiformula.val_sigma, pair_defined.iff]
  constructor
  · rintro ⟨w, _, ⟨⟨zero, rfl⟩, ok⟩ | ⟨⟨one, rfl⟩, ok⟩⟩
    · exact .inl ⟨zero, ok⟩
    · exact .inr ⟨one, ok⟩
  · rintro (⟨zero, ok⟩ | ⟨one, ok⟩)
    · exact ⟨witness, le_pair_right _ _, .inl ⟨⟨zero, rfl⟩, ok⟩⟩
    · exact ⟨witness, le_pair_right _ _, .inr ⟨⟨one, rfl⟩, ok⟩⟩

theorem reject_unknown_tag (code tag witness : V) (zero : tag ≠ 0) (one : tag ≠ 1) :
    ¬(tagged left right).formula.val.Evalb ![code,⟪tag,witness⟫] := by
  simp [tagged_eval, zero, one]

theorem exists_tagged_iff (code : V) :
    (∃ stamp : V, (tagged left right).formula.val.Evalb ![code,stamp]) ↔
      (∃ w : V, left.formula.val.Evalb ![code,w]) ∨
      (∃ w : V, right.formula.val.Evalb ![code,w]) := by
  constructor
  · rintro ⟨stamp, ok⟩
    have taggedCode := tagged_eval left right code (π₁ stamp) (π₂ stamp)
    rw [pair_unpair] at taggedCode
    rcases taggedCode.mp ok with h | h
    · exact .inl ⟨_, h.2⟩
    · exact .inr ⟨_, h.2⟩
  · rintro (⟨w, ok⟩ | ⟨w, ok⟩)
    · exact ⟨⟪0,w⟫, (tagged_eval left right code 0 w).mpr (.inl ⟨rfl, ok⟩)⟩
    · exact ⟨⟪1,w⟫, (tagged_eval left right code 1 w).mpr (.inr ⟨rfl, ok⟩)⟩

end Craig.CertificateCheck

variable {L : Language} [L.Encodable] [L.LORDefinable] {T U : Theory L}

namespace CertifiedPresentation

/-- The single new axiom requires no enumeration of a schema. -/
noncomputable def singleton (p : FFL.FirstOrder.Sentence L) :
    CertifiedPresentation ({p} : Theory L) where
  certificates := Craig.CertificateCheck.singleCode (⌜p⌝ : Nat)
  certified q := by
    simp [Craig.CertificateCheck.singleCode_eval, Sentence.quote_inj_iff]

/-- Extend by a second presented theory, possibly an infinite schema. -/
def extend (P : CertifiedPresentation T) (Q : CertifiedPresentation U) :
    CertifiedPresentation ({q | AxiomSet.extend (· ∈ T) (· ∈ U) q} : Theory L) where
  certificates := P.certificates.tagged Q.certificates
  certified p := by
    change (p ∈ T ∨ p ∈ U) ↔ _
    rw [P.certified, Q.certified, Craig.CertificateCheck.exists_tagged_iff]

noncomputable def adjoin (P : CertifiedPresentation T) (p : FFL.FirstOrder.Sentence L) :
    CertifiedPresentation ({q | AxiomSet.adjoin (· ∈ T) p q} : Theory L) :=
  P.extend (singleton p)

/-- At the right tag, exactly the newly adjoined sentence with stamp zero is
accepted. A base certificate for some other sentence cannot bypass this test. -/
theorem adjoin_right_iff (P : CertifiedPresentation T)
    (p q : FFL.FirstOrder.Sentence L) (w : Nat) :
    (P.adjoin p).certificates.formula.val.Evalb ![(⌜q⌝ : Nat),⟪1,w⟫] ↔ q = p ∧ w = 0 := by
  simp [adjoin, extend, singleton, Craig.CertificateCheck.tagged_eval,
    Craig.CertificateCheck.singleCode_eval, Sentence.quote_inj_iff]

/-- At the left tag the original checker is run unchanged, even at a nonstandard code. -/
theorem adjoin_left_iff (P : CertifiedPresentation T) (p : FFL.FirstOrder.Sentence L)
    {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (code w : V) :
    (P.adjoin p).certificates.formula.val.Evalb ![code,⟪0,w⟫] ↔
      P.certificates.formula.val.Evalb ![code,w] := by
  simp [adjoin, extend, Craig.CertificateCheck.tagged_eval]

/-- Forget the witness format by existentially quantifying the stamp. -/
def toEffective (P : CertifiedPresentation T) : EffectivePresentation T where
  enumeration := .mkSigma “code. ∃ stamp, !P.certificates.formula.sigma code stamp”
  correct p := by
    rw [P.certified p]
    simp [Bounding.HierarchySymbol.Semiformula.val_sigma]

theorem toEffective_eval (P : CertifiedPresentation T)
    {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (code : V) :
    P.toEffective.enumeration.val.Evalb ![code] ↔
      ∃ w : V, P.certificates.formula.val.Evalb ![code,w] := by
  simp [toEffective, Bounding.HierarchySymbol.Semiformula.val_sigma]

end CertifiedPresentation

namespace EffectivePresentation

/-- Direct Σ₁ disjunction avoids constructing and then re-enumerating certificates.
Use `P.toCertified.extend Q.toCertified` instead to retain explicit branch tags. -/
def extend (P : EffectivePresentation T) (Q : EffectivePresentation U) :
    EffectivePresentation ({q | AxiomSet.extend (· ∈ T) (· ∈ U) q} : Theory L) where
  enumeration := .mkSigma “code. !P.enumeration code ∨ !Q.enumeration code”
  correct p := by
    change (p ∈ T ∨ p ∈ U) ↔ _
    simp [P.correct, Q.correct]

noncomputable def singleton (p : FFL.FirstOrder.Sentence L) :
    EffectivePresentation ({p} : Theory L) :=
  (CertifiedPresentation.singleton p).toEffective

noncomputable def adjoin (P : EffectivePresentation T) (p : FFL.FirstOrder.Sentence L) :
    EffectivePresentation ({q | AxiomSet.adjoin (· ∈ T) p q} : Theory L) :=
  P.extend (singleton p)

/-- This is a law of the arithmetic formulas, not a claim that all model
elements are codes of standard sentences. -/
theorem extend_eval (P : EffectivePresentation T) (Q : EffectivePresentation U)
    {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (code : V) :
    (P.extend Q).enumeration.val.Evalb ![code] ↔
      P.enumeration.val.Evalb ![code] ∨ Q.enumeration.val.Evalb ![code] := by
  simp [extend]

/-- In any such model the singleton branch compares against the numeral
for the supplied *standard* sentence. -/
theorem adjoin_eval (P : EffectivePresentation T) (p : FFL.FirstOrder.Sentence L)
    {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (code : V) :
    (P.adjoin p).enumeration.val.Evalb ![code] ↔
      P.enumeration.val.Evalb ![code] ∨ code = ((⌜p⌝ : Nat) : V) := by
  rw [adjoin, extend_eval, singleton, CertifiedPresentation.toEffective_eval]
  simp [CertifiedPresentation.singleton, Craig.CertificateCheck.singleCode_eval]

/-- The two compilation paths agree on existence of a witness, not necessarily
on its representation. No internal proof-code conversion is assumed. -/
theorem extend_certified_iff (P : EffectivePresentation T) (Q : EffectivePresentation U)
    {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (code : V) :
    (P.extend Q).enumeration.val.Evalb ![code] ↔
      ∃ stamp : V, (P.toCertified.extend Q.toCertified).certificates.formula.val.Evalb ![code,stamp] := by
  rw [extend_eval, Craig.certified_iff P.enumeration, Craig.certified_iff Q.enumeration]
  exact (Craig.CertificateCheck.exists_tagged_iff P.certificates Q.certificates code).symm

end EffectivePresentation

end OpenTuring.Arithmetic
