module
import OTAxiomCheck
import OpenTuring.FirstOrder.InternalTermEvaluation.Quotes

set_option warningAsError true
assert_not_imported OpenTuring.Theory.NF.Axioms OpenTuring.Theory.ZF.Axioms
  OpenTuring.RegisterMachine.Basic

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open OpenTuring.FirstOrder.InternalTermEvaluation

example {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
    {L : Language} [L.Encodable] [L.LORDefinable] (algebra : Algebra V)
    (bounds default : V) {code : V} (formed : IsUTerm L code) :
    algebra.eval L bounds default (termShift L code) = algebra.eval L bounds default code :=
  algebra.eval_shift bounds default formed

example {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
    {L : Language} [L.Encodable] [L.LORDefinable] (algebra : Algebra V)
    (bounds default : V) {scope target replacement code : V}
    (formed : IsSemiterm L scope code) (substitution : IsSemitermVec L scope target replacement) :
    algebra.eval L bounds default (termSubst L replacement code) =
      algebra.eval L (algebra.evalVec L scope bounds default replacement) default code :=
  algebra.eval_subst bounds default formed substitution

example {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
    {L : Language} [L.Encodable] [L.LORDefinable] (algebra : Algebra V)
    (source : Tarski.Structure L V) (compatible : algebra.Compatible source)
    {n : Nat} (t : ClosedSemiterm L n) (bounds : Fin n → V) (default : V) :
    algebra.eval L (matrixToVec bounds) default (⌜t⌝ : V) =
      t.val (s := source) bounds Empty.elim :=
  algebra.eval_quote_closed source compatible t bounds default

run_cmd OTAxiomCheck.check .exact OTAxiomCheck.standard [
  `OpenTuring.FirstOrder.InternalTermEvaluation.Algebra.eval_defined,
  `OpenTuring.FirstOrder.InternalTermEvaluation.Algebra.eval_shift,
  `OpenTuring.FirstOrder.InternalTermEvaluation.Algebra.eval_bShift,
  `OpenTuring.FirstOrder.InternalTermEvaluation.Algebra.eval_subst,
  `OpenTuring.FirstOrder.InternalTermEvaluation.Algebra.evalVec_subst,
  `OpenTuring.FirstOrder.InternalTermEvaluation.Algebra.eval_quote_closed]
