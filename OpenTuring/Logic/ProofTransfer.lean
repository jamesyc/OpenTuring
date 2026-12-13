module
public import Mathlib.Computability.Partrec
public import OpenTuring.Logic.ProofTransfer.Contracts

/-! Contracts for a chosen translation. A transformation of proof codes
carries its own computability proof. Internal correctness has to hold for
all codes of the selected arithmetic model, including nonstandard codes. -/
@[expose] public section

namespace OpenTuring.Logic.ProofTransfer

/-- The first argument of each proof predicate is a proof code; the
second is the sentence it proves. Both code maps are effective. -/
structure ProofCompiler (source target : Nat → Nat → Prop) where
  sentence : Nat → Nat
  proof : Nat → Nat
  sentence_computable : Computable sentence
  proof_computable : Computable proof
  correct : ∀ d p, source d p → target (proof d) (sentence p)

theorem ProofCompiler.preserves_derivations {source target : Nat → Nat → Prop}
    (C : ProofCompiler source target) : DerivationPreservation C.sentence
      (fun p => ∃ d, source d p) (fun q => ∃ e, target e q) :=
  fun p ⟨d, hd⟩ => ⟨C.proof d, C.correct d p hd⟩

def ProofCompiler.identity (P : Nat → Nat → Prop) : ProofCompiler P P where
  sentence := id
  proof := id
  sentence_computable := Computable.id
  proof_computable := Computable.id
  correct := fun _ _ h => h

def ProofCompiler.comp {a b c : Nat → Nat → Prop} (first : ProofCompiler a b) (second : ProofCompiler b c) :
    ProofCompiler a c where
  sentence := second.sentence ∘ first.sentence
  proof := second.proof ∘ first.proof
  sentence_computable := second.sentence_computable.comp first.sentence_computable
  proof_computable := second.proof_computable.comp first.proof_computable
  correct := fun d p hd => second.correct _ _ (first.correct d p hd)

/-- A reading of a chosen compiler in one model. The caller selects the
internal code maps and proof predicates. Agreement on numerals and
preservation at arbitrary internal codes are independent obligations. -/
structure InternalCorrectness {source target : Nat → Nat → Prop}
    (C : ProofCompiler source target) {M : Type*} (numeral : Nat → M)
    (sentence proof : M → M) (sourceProof targetProof : M → M → Prop) : Prop where
  sentence_numeral : ∀ p, sentence (numeral p) = numeral (C.sentence p)
  proof_numeral : ∀ d, proof (numeral d) = numeral (C.proof d)
  preserves : ∀ d p, sourceProof d p → targetProof (proof d) (sentence p)

/-- A code map agrees with the ordinary translation on the selected quotations. -/
def QuoteAgreement {F : Type u} {G : Type v} (translate : F → G) (code : Nat → Nat)
    (quoteSource : F → Nat) (quoteTarget : G → Nat) : Prop :=
  ∀ p, code (quoteSource p) = quoteTarget (translate p)

theorem QuoteAgreement.comp {F : Type u} {G : Type v} {H : Type w}
    {f : F → G} {g : G → H} {c d : Nat → Nat}
    {qF : F → Nat} {qG : G → Nat} {qH : H → Nat}
    (first : QuoteAgreement f c qF qG) (second : QuoteAgreement g d qG qH) :
    QuoteAgreement (g ∘ f) (d ∘ c) qF qH := by
  intro p
  exact (congrArg d (first p)).trans (second (f p))

theorem ProofCompiler.derivations_on_quotes {F : Type u} {G : Type v}
    {source target : Nat → Nat → Prop} (C : ProofCompiler source target)
    {translate : F → G} {quoteSource : F → Nat} {quoteTarget : G → Nat}
    (agrees : QuoteAgreement translate C.sentence quoteSource quoteTarget) :
    DerivationPreservation translate (fun p => ∃ d, source d (quoteSource p))
      (fun q => ∃ e, target e (quoteTarget q)) := by
  rintro p ⟨d, proof⟩
  exact ⟨C.proof d, (agrees p) ▸ C.correct d (quoteSource p) proof⟩

theorem InternalCorrectness.identity (source : Nat → Nat → Prop) {M : Type u}
    (numeral : Nat → M) (proofPredicate : M → M → Prop) :
    InternalCorrectness (ProofCompiler.identity source) numeral id id proofPredicate proofPredicate :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ _ h => h⟩

/-- Composition requires a common internal reading of the intermediate
proof predicate, not merely agreement on numeral codes. -/
theorem InternalCorrectness.comp {a b c : Nat → Nat → Prop}
    {first : ProofCompiler a b} {second : ProofCompiler b c}
    {M : Type u} {numeral : Nat → M} {s₁ d₁ s₂ d₂ : M → M} {P Q R : M → M → Prop}
    (h₁ : InternalCorrectness first numeral s₁ d₁ P Q)
    (h₂ : InternalCorrectness second numeral s₂ d₂ Q R) :
    InternalCorrectness (first.comp second) numeral (s₂ ∘ s₁) (d₂ ∘ d₁) P R where
  sentence_numeral p := (congrArg s₂ (h₁.sentence_numeral p)).trans (h₂.sentence_numeral _)
  proof_numeral d := (congrArg d₂ (h₁.proof_numeral d)).trans (h₂.proof_numeral _)
  preserves d p h := h₂.preserves _ _ (h₁.preserves d p h)

end OpenTuring.Logic.ProofTransfer
