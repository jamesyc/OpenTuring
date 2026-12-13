module
public import OpenTuring.Logic.ProofTransfer

/-! Optional calibration of internal proof predicates against their external meaning.

`InternalCorrectness` deliberately accepts arbitrary internal predicates. A
`ProofPredicateReading` separately identifies a predicate on standard numeral
codes. `RepresentedInternalCorrectness` combines that identification with
preservation for every code in the selected model, including nonstandard codes.

This semantic contract does not assert syntactic definability. A caller that
needs a formula or a complexity bound must supply that further representation.
-/
@[expose] public section
namespace OpenTuring.Logic.ProofTransfer

/-- The internal predicate agrees with the external proof relation on numeral codes.
The first argument is the proof code and the second is its conclusion. -/
structure ProofPredicateReading {M : Type u} (numeral : Nat → M)
    (external : Nat → Nat → Prop) (internal : M → M → Prop) : Prop where
  on_numerals : ∀ d p, internal (numeral d) (numeral p) ↔ external d p

/-- Internal compiler correctness with explicit readings of both proof predicates. -/
structure RepresentedInternalCorrectness {source target : Nat → Nat → Prop}
    (C : ProofCompiler source target) {M : Type u} (numeral : Nat → M)
    (sentence proof : M → M) (sourceProof targetProof : M → M → Prop) : Prop
    extends InternalCorrectness C numeral sentence proof sourceProof targetProof where
  source_reading : ProofPredicateReading numeral source sourceProof
  target_reading : ProofPredicateReading numeral target targetProof

namespace RepresentedInternalCorrectness

variable {source target : Nat → Nat → Prop} {C : ProofCompiler source target}
variable {M : Type u} {numeral : Nat → M} {sentence proof : M → M}
variable {sourceProof targetProof : M → M → Prop}

/-- Standard external proofs are accepted by the selected internal target predicate. -/
theorem internal_of_external
    (h : RepresentedInternalCorrectness C numeral sentence proof sourceProof targetProof)
    {d p : Nat} (checked : source d p) :
    targetProof (proof (numeral d)) (sentence (numeral p)) :=
  h.preserves _ _ ((h.source_reading.on_numerals d p).mpr checked)

/-- Read a transported internal proof back at its external numeral codes. -/
theorem external_of_internal
    (h : RepresentedInternalCorrectness C numeral sentence proof sourceProof targetProof)
    {d p : Nat} (checked : sourceProof (numeral d) (numeral p)) :
    target (C.proof d) (C.sentence p) := by
  apply (h.target_reading.on_numerals (C.proof d) (C.sentence p)).mp
  simpa only [h.proof_numeral, h.sentence_numeral] using h.preserves _ _ checked

/-- Identity needs an actual reading of its proof predicate. -/
theorem identity (source : Nat → Nat → Prop) (numeral : Nat → M)
    (proofPredicate : M → M → Prop)
    (reading : ProofPredicateReading numeral source proofPredicate) :
    RepresentedInternalCorrectness (ProofCompiler.identity source) numeral id id
      proofPredicate proofPredicate where
  toInternalCorrectness := InternalCorrectness.identity source numeral proofPredicate
  source_reading := reading
  target_reading := reading

/-- Composition shares the entire intermediate internal predicate, not only its
behavior on standard numerals. -/
theorem comp {a b c : Nat → Nat → Prop}
    {first : ProofCompiler a b} {second : ProofCompiler b c}
    {s₁ d₁ s₂ d₂ : M → M} {P Q R : M → M → Prop}
    (h₁ : RepresentedInternalCorrectness first numeral s₁ d₁ P Q)
    (h₂ : RepresentedInternalCorrectness second numeral s₂ d₂ Q R) :
    RepresentedInternalCorrectness (first.comp second) numeral (s₂ ∘ s₁) (d₂ ∘ d₁) P R where
  toInternalCorrectness := h₁.toInternalCorrectness.comp h₂.toInternalCorrectness
  source_reading := h₁.source_reading
  target_reading := h₂.target_reading

end RepresentedInternalCorrectness
end OpenTuring.Logic.ProofTransfer
