module
import OpenTuring.Logic.ProofTransfer.Represented

set_option warningAsError true


assert_not_imported OpenTuring.Logic.Membership OpenTuring.Theory.ZF.Axioms
  OpenTuring.Calculus.CGB2.Certificates.Theory

open OpenTuring.Logic.ProofTransfer

example : ¬ProofPredicateReading (M := Nat) id
    (fun _ _ => False) (fun _ _ => True) := by
  intro reading
  exact (reading.on_numerals 0 0).mp trivial

example (P : Nat → Nat → Prop) :
    RepresentedInternalCorrectness (ProofCompiler.identity P) id id id P P :=
  .identity P id P ⟨fun _ _ => Iff.rfl⟩

example {a b c : Nat → Nat → Prop} {f : ProofCompiler a b} {g : ProofCompiler b c}
    {M : Type} {numeral : Nat → M} {s₁ d₁ s₂ d₂ : M → M} {P Q R : M → M → Prop}
    (first : RepresentedInternalCorrectness f numeral s₁ d₁ P Q)
    (second : RepresentedInternalCorrectness g numeral s₂ d₂ Q R) :
    RepresentedInternalCorrectness (f.comp g) numeral (s₂ ∘ s₁) (d₂ ∘ d₁) P R :=
  first.comp second
