module
import OpenTuring.Logic.ProofTransfer
open OpenTuring.Logic.ProofTransfer

example (P : Nat → Nat → Prop) : ProofCompiler P P where
  sentence := id
  proof := id
  sentence_computable := Computable.id
  proof_computable := Computable.id
  correct := fun _ _ h => h

example {a b c : Nat → Nat → Prop} (f : ProofCompiler a b) (g : ProofCompiler b c) :
    DerivationPreservation (g.sentence ∘ f.sentence) (fun p => ∃ d, a d p) (fun q => ∃ e, c e q) :=
  (f.comp g).preserves_derivations

example {P Q R : Nat → Nat → Prop} (first : ProofCompiler P Q) (second : ProofCompiler Q R)
    (quoteF : Bool → Nat) (quoteG : Nat → Nat) (quoteH : Nat → Nat)
    (f : Bool → Nat) (g : Nat → Nat)
    (h₁ : QuoteAgreement f first.sentence quoteF quoteG)
    (h₂ : QuoteAgreement g second.sentence quoteG quoteH) :
    DerivationPreservation (g ∘ f) (fun p => ∃ d, P d (quoteF p)) (fun q => ∃ d, R d (quoteH q)) :=
  (first.comp second).derivations_on_quotes (h₁.comp h₂)

example {P Q R : Nat → Nat → Prop} (first : ProofCompiler P Q) (second : ProofCompiler Q R)
    {M : Type} (numeral : Nat → M) {p q r : M → M → Prop} {fstS sndS fstD sndD : M → M}
    (h₁ : InternalCorrectness first numeral fstS fstD p q)
    (h₂ : InternalCorrectness second numeral sndS sndD q r) {d s : M} (hd : p d s) :
    r (sndD (fstD d)) (sndS (fstS s)) :=
  (h₁.comp h₂).preserves d s hd
