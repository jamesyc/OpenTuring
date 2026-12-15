module
import OTAxiomCheck
import OpenTuring.Theory.NF.FiniteAxioms.LocalAtoms

set_option warningAsError true
assert_not_imported OpenTuring.Theory.ZF.Axioms OpenTuring.RegisterMachine.Basic

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open OpenTuring.Theory.NF.FiniteAxioms

-- Reject the whole input, rather than returning a partial list of atoms.
example : Numerical.atoms? (Syntax.eqAtom Syntax.x Syntax.y ⋏ (∀¹ ⊤)) = none := rfl

example (c : Clause) : Numerical.atoms? (Syntax.body c) = some (Numerical.atoms (Syntax.body c)) :=
  Numerical.readOpen?_of_open _ (Syntax.body_open c)

example (c : Clause) :
    ((Syntax.body c :: Syntax.extraGuards c).mapM Numerical.atoms?).map List.flatten =
      some (Numerical.support c) :=
  Numerical.support_checked c

example {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
    (bounds : V) {symbol left right : V} (symbol_lt : symbol < 32)
    (left_formed : IsUTerm language left) (right_formed : IsUTerm language right) :
    LocalTerms.term bounds (^func 2 symbol (left ∷ right ∷ 0)) =
      Numerical.pairValue symbol
        (Numerical.pairValue (LocalTerms.term bounds left) (LocalTerms.term bounds right))+1 :=
  LocalTerms.term_binary bounds symbol_lt left_formed right_formed

example {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
    {n : Nat} (t : ClosedSemiterm language n) (bounds : Fin n → V) :
    LocalTerms.term (matrixToVec bounds) (⌜t⌝ : V) =
      (Numerical.terms.translate t).val bounds Empty.elim :=
  LocalTerms.term_quote_closed t bounds

example {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
    (bounds : V) {arity symbol arguments scope target replacement : V}
    (relation : language.IsRel arity symbol)
    (formed : IsSemitermVec language arity scope arguments)
    (substitution : IsSemitermVec language scope target replacement) :
    LocalAtoms.atom bounds symbol (termSubstVec language arity replacement arguments) =
      LocalAtoms.atom (LocalTerms.terms scope bounds replacement) symbol arguments :=
  LocalAtoms.atom_subst bounds relation formed substitution

run_cmd OTAxiomCheck.check .exact OTAxiomCheck.standard [
  `OpenTuring.Theory.NF.FiniteAxioms.Numerical.quantifierFree_iff_open,
  `OpenTuring.Theory.NF.FiniteAxioms.Numerical.readOpen?_eq_none,
  `OpenTuring.Theory.NF.FiniteAxioms.Numerical.support_checked,
  `OpenTuring.Theory.NF.FiniteAxioms.LocalTerms.term_defined,
  `OpenTuring.Theory.NF.FiniteAxioms.LocalTerms.term_binary,
  `OpenTuring.Theory.NF.FiniteAxioms.LocalTerms.term_subst,
  `OpenTuring.Theory.NF.FiniteAxioms.LocalTerms.term_quote_closed,
  `OpenTuring.Theory.NF.FiniteAxioms.LocalAtoms.atom_defined,
  `OpenTuring.Theory.NF.FiniteAxioms.LocalAtoms.atom_shift,
  `OpenTuring.Theory.NF.FiniteAxioms.LocalAtoms.atom_subst,
  `OpenTuring.Theory.NF.FiniteAxioms.LocalAtoms.atom_quote_closed]
