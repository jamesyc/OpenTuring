module
import OpenTuring.Logic.ProofTransfer.SequentMap.Typed
import OpenTuring.FirstOrder.MembershipLanguage

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic OpenTuring.Logic.ProofTransfer
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]

/-- Interpret the membership language in an extension with the same syntax. -/
private def sameSyntax : SequentMap ℒₛₑₜ ℒₛₑₜ V where
  formula _ p := p
  image _ s := s
  definedImage := by definability
  formulaSet _ := id
  member _ := id
  insert_iff _ _ _ _ := .rfl
  mono _ := id
  shift_iff _ _ _ _ := .rfl
  truth _ := rfl
  negation _ _ _ := rfl
  conjunction _ _ _ _ _ := rfl
  disjunction _ _ _ _ _ := rfl

private theorem extensionRules {T U : Theory ℒₛₑₜ} [T.Δ₁] [U.Δ₁]
    (extendsAxioms : T.Δ₁Class (V := V) ⊆ U.Δ₁Class) : IntroRules (sameSyntax (V := V)) T U where
  axiom_step := fun _ _ p hs hp ha => Derivable.by_axm hs p hp (extendsAxioms ha)
  forall_step := fun _ _ _ _ hp ih => Derivable.all_m hp ih
  exists_step := fun _ _ _ _ _ hp ht ih => Derivable.ex_m hp ht ih

example {T U : Theory ℒₛₑₜ} [T.Δ₁] [U.Δ₁] (extendsAxioms : T.Δ₁Class (V := V) ⊆ U.Δ₁Class)
    {d : V} (hd : Derivation T d) : Derivable U (fstIdx d) :=
  sameSyntax.derivation (extensionRules extendsAxioms) hd d le_rfl

noncomputable example {T U : Theory ℒₛₑₜ} [T.Δ₁] [U.Δ₁]
    (extendsAxioms : T.Δ₁Class (V := V) ⊆ U.Δ₁Class) {s : Sequent V ℒₛₑₜ}
    (d : TDerivation (T.internalize V) s) :
    TDerivation (U.internalize V) (sameSyntax.mapSequent d.val s) :=
  sameSyntax.transport (extensionRules extendsAxioms) d d.val le_rfl
