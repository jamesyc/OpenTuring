module
public import OpenTuring.ClassicalProof.Arithmetic.CertificateVerification
@[expose] public section

namespace OpenTuring.Calculus.CGB2.Proof
open OpenTuring.FirstOrder
open _root_.FirstOrder _root_.FirstOrder.Language OpenTuring.Arithmetic.Model

/-- An interpretation of the actual internal Hilbert rules. The relation is
kept separate from the bounded arithmetic proof-certificate predicate. -/
structure CProofRules {A : Type*} [L_arith.Structure A] (P : A → Prop) : Prop where
  zero : P (zeroA A)
  a16 : ∀ a d h, P (cAxA16A A a d h)
  a5 : ∀ a d h, P (cAxA5'A A a d h)
  a2 : ∀ d h, P (cAxA2A A d h)
  a7 : ∀ a d h u, leA A u d → P (cAxA7A A a d h u)
  gate : ∀ a d h, a ≠ d → a ≠ h → P (cAxGA A a d h)
  mp : ∀ {a b}, P (cIA A a b) → P a → P b
  gen : ∀ x {p}, P p → P (cQA A x p)

/-- The induction principle may come from either arithmetic presentation.
Its predicate concerns the actual internally indexed certificate lines. -/
theorem CProofRules.eliminate {A : Type*} [L_arith.Structure A] {P : A → Prop}
    (rules : CProofRules P) (hPA : A ⊨ PA)
    (induct : ∀ len a b : A,
      let valid := fun i => leA A i len → P (betaA A a b i)
      (∀ i, (∀ j, ltA A j i → valid j) → valid i) → ∀ i, valid i)
    {p : A} (proof : CProofA A p) : P p := by
  obtain ⟨certificate, steps, final⟩ := proof
  let len := cFstA A certificate
  let a := cFstA A (cSndA A certificate)
  let b := cSndA A (cSndA A certificate)
  have all : ∀ i, leA A i len → P (betaA A a b i) := by
    apply induct len a b
    intro i ih bounded
    have previous {j : A} (earlier : ltA A j i) : P (betaA A a b j) :=
      ih j earlier (pa_le_trans hPA ((pa_lt_iff_le_and_ne hPA).mp earlier).1 bounded)
    rcases steps i bounded with zero | ⟨x, d, h, _, _, _, formula⟩ |
      ⟨d, h, _, _, formula⟩ | ⟨x, d, h, _, _, _, formula⟩ |
      ⟨x, d, h, u, _, _, _, below, formula⟩ |
      ⟨x, d, h, _, _, _, different, distinct, formula⟩ |
      ⟨j, k, hj, hk, implication⟩ | ⟨j, x, hj, _, formula⟩
    · exact zero ▸ rules.zero
    · exact formula ▸ rules.a16 x d h
    · exact formula ▸ rules.a2 d h
    · exact formula ▸ rules.a5 x d h
    · exact formula ▸ rules.a7 x d h u below
    · exact formula ▸ rules.gate x d h different distinct
    · exact rules.mp (implication ▸ previous hj) (previous hk)
    · exact formula ▸ rules.gen x (previous hj)
  exact final ▸ all len (pa_le_refl hPA len)

/-- Eliminate a possibly nonstandard proof certificate using definable
induction. An external induction on a Lean derivation would not suffice. -/
theorem cProof_eliminate {A : Type*} [L_arith.Structure A] (hPA : A ⊨ PA)
    {P : A → Prop} (defined : FiniteDefinable L_arith A (fun arguments : Fin 1 → A => (P) (arguments 0))) (rules : CProofRules P)
    {p : A} (proof : CProofA A p) : P p := by
  refine rules.eliminate hPA ?_ proof
  intro len a b
  have invariant : FiniteDefinable L_arith A (fun arguments : Fin 1 → A => ((fun i => leA A i len → P (betaA A a b i))) (arguments 0)) :=
    ((FiniteDefinable.app₂ definable_le (FiniteDefinableFunction.proj 0) (FiniteDefinableFunction.const len))).imp
      (defined.comp (pa_definable_beta hPA (FiniteDefinableFunction.const a)
        (FiniteDefinableFunction.const b) (FiniteDefinableFunction.proj 0)))
  exact pa_strong_induction hPA (P := fun i => leA A i len → P (betaA A a b i)) invariant

end OpenTuring.Calculus.CGB2.Proof
