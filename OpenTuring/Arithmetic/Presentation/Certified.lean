module
public import OpenTuring.Arithmetic.Presentation.CraigPadding
@[expose] public section

namespace OpenTuring.Arithmetic

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping FFL.Entailment
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

/-- The axiom predicate accepts exactly the sentences with a standard
certificate. The checker itself carries its internal Δ₁ well-definedness law. -/
structure CertifiedPresentation {L : Language} [L.Encodable] [L.LORDefinable] (T : Theory L) where
  certificates : Craig.CertificateCheck
  certified : ∀ p : FFL.FirstOrder.Sentence L, p ∈ T ↔
    ∃ n : Nat, certificates.formula.val.Evalb ![(⌜p⌝ : Nat), n]

namespace CertifiedPresentation

variable {L : Language} [L.Encodable] [L.LORDefinable] {T : Theory L} (P : CertifiedPresentation T)

noncomputable abbrev padded := Craig.Language.paddedTheory L P.certificates

theorem proves_axiom {p : FFL.FirstOrder.Sentence L} (hp : p ∈ T) : P.padded ⊢ p := by
  obtain ⟨n, h⟩ := (P.certified p).mp hp
  exact Craig.Language.proves_of_certificate L _ _ n h

omit [L.Encodable] [L.LORDefinable] in
private theorem models_verums (V : Type*) [Tarski.Structure L V] [Nonempty V] (n : Nat) :
    V↓[L] ⊧ Craig.Language.verums L n := by
  induction n with
  | zero => simp [Craig.Language.verums]
  | succ n ih => simpa [Craig.Language.verums, models_iff] using ih

theorem models_iff (V : Type*) [Tarski.Structure L V] [Nonempty V] :
    V↓[L] ⊧* P.padded ↔ V↓[L] ⊧* T := by
  constructor
  · intro model
    apply models_theory_iff.mpr
    intro p hp
    exact consequence_iff.mp (Theory.Proof.sound (P.proves_axiom hp)) V model
  · intro model
    apply models_theory_iff.mpr
    intro p hp
    obtain ⟨φ, n, rfl, ok⟩ := Craig.Language.unpad L P.certificates hp
    simpa [FFL.FirstOrder.models_iff] using
      And.intro (models_theory_iff.mp model φ ((P.certified φ).mpr ⟨n, ok⟩)) (models_verums (L := L) V n)

omit [L.Encodable] [L.LORDefinable] in
private theorem proves_verums (T : Theory L) (n : Nat) : T ⊢ Craig.Language.verums L n := by
  induction n with
  | zero => exact verum
  | succ n ih => exact K_intro verum ih

/-- Replace each original axiom by its certified padded proof. Foundation's
strong-cut operation splices those proofs into the input derivation. -/
theorem original_le_padded : T ⪯ P.padded :=
  WeakerThan.ofAxm! fun {_} hp => P.proves_axiom hp

/-- Erase padding by proving each padded axiom from its original conjunct and
the logical padding. This uses only proof composition. -/
theorem padded_le_original : P.padded ⪯ T := by
  apply WeakerThan.ofAxm!
  intro p hp
  obtain ⟨φ, n, rfl, accepted⟩ := Craig.Language.unpad L P.certificates hp
  exact K_intro (by_axm ((P.certified φ).mpr ⟨n, accepted⟩)) (proves_verums T n)

/-- Ordinary derivability agrees by syntactic axiom replacement in both directions. -/
theorem padded_derives_iff (p : FFL.FirstOrder.Sentence L) : P.padded ⊢ p ↔ T ⊢ p :=
  ⟨P.padded_le_original.pbl, P.original_le_padded.pbl⟩

/-- Two presentations of the same mathematical theory have the same ordinary theorems. -/
theorem derives_iff (Q : CertifiedPresentation T) (p : FFL.FirstOrder.Sentence L) :
    P.padded ⊢ p ↔ Q.padded ⊢ p :=
  (P.padded_derives_iff p).trans (Q.padded_derives_iff p).symm

end CertifiedPresentation
end OpenTuring.Arithmetic
