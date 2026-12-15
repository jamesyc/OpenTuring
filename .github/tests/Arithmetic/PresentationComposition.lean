module
import OpenTuring.Arithmetic.Presentation.Composition

set_option warningAsError true
assert_not_imported OpenTuring.Theory.NF.Axioms OpenTuring.Theory.ZF.Axioms

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open OpenTuring.Arithmetic OpenTuring.Logic

variable {L : Language} [L.Encodable] [L.LORDefinable] {T U : Theory L}
variable (P : CertifiedPresentation T) (p q : FFL.FirstOrder.Sentence L)

-- Tag 1 introduces exactly one sentence. A different sentence or payload
-- cannot borrow an existing base certificate, even when the tag is valid.
example : (P.adjoin p).certificates.formula.val.Evalb ![(⌜p⌝ : Nat),⟪1,0⟫] :=
  (P.adjoin_right_iff p p 0).mpr ⟨rfl, rfl⟩

example (different : q ≠ p) :
    ¬(P.adjoin p).certificates.formula.val.Evalb ![(⌜q⌝ : Nat),⟪1,0⟫] :=
  fun accepted => different ((P.adjoin_right_iff p q 0).mp accepted).1

example : ¬(P.adjoin p).certificates.formula.val.Evalb ![(⌜p⌝ : Nat),⟪1,1⟫] :=
  fun accepted => _root_.one_ne_zero ((P.adjoin_right_iff p p 1).mp accepted).2

example : ¬(P.adjoin p).certificates.formula.val.Evalb ![(⌜p⌝ : Nat),⟪2,0⟫] :=
  Craig.CertificateCheck.reject_unknown_tag P.certificates
    (CertifiedPresentation.singleton p).certificates _ _ _ (by decide) (by decide)

-- Overlap is allowed: both disjoint certificate formats can witness one axiom.
example (w : Nat) (old : P.certificates.formula.val.Evalb ![(⌜p⌝ : Nat),w]) :
    (P.adjoin p).certificates.formula.val.Evalb ![(⌜p⌝ : Nat),⟪0,w⟫] ∧
    (P.adjoin p).certificates.formula.val.Evalb ![(⌜p⌝ : Nat),⟪1,0⟫] :=
  ⟨(P.adjoin_left_iff p _ _).mpr old, (P.adjoin_right_iff p p 0).mpr ⟨rfl,rfl⟩⟩

-- A second schema may itself have a nontrivial enumeration. The two
-- presentation paths have the same ordinary consequences, not the same codes.
example (A : EffectivePresentation T) (B : EffectivePresentation U) :
    (A.extend B).padded ⊢ q ↔ (A.toCertified.extend B.toCertified).padded ⊢ q :=
  (A.extend B).toCertified.derives_iff (A.toCertified.extend B.toCertified) q

example : (P.adjoin p).padded ⊢ q ↔ ({r | AxiomSet.adjoin (· ∈ T) p r} : Theory L) ⊢ q :=
  (P.adjoin p).padded_derives_iff q

-- The internal assertion is explicitly about evaluation of arithmetic formulas.
example (A : EffectivePresentation T) (B : EffectivePresentation U)
    {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (x : V) :
    (A.extend B).enumeration.val.Evalb ![x] ↔
      ∃ t : V, (A.toCertified.extend B.toCertified).certificates.formula.val.Evalb ![x,t] :=
  A.extend_certified_iff B x

-- A sentence outside both packages has no certificate at all, not merely no
-- witness with a particular tag.
example (notBase : q ∉ T) (different : q ≠ p) :
    ¬∃ t : Nat, (P.adjoin p).certificates.formula.val.Evalb ![(⌜q⌝ : Nat),t] := by
  intro h
  exact ((P.adjoin p).certified q |>.mpr h : q ∈ T ∨ q = p).elim notBase different

example (A : EffectivePresentation T)
    {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (x : V) :
    (A.adjoin p).enumeration.val.Evalb ![x] ↔
      A.enumeration.val.Evalb ![x] ∨ x = ((⌜p⌝ : Nat) : V) :=
  A.adjoin_eval p x
