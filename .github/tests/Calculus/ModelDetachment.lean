module
import OTAxiomCheck
import OpenTuring.Calculus.Detachment.Model
import OpenTuring.Calculus.Detachment.ModelHeaders
import OpenTuring.Calculus.BinaryImplication.ModelTags
import OpenTuring.Arithmetic.Model.CantorStack

set_option warningAsError true
assert_not_imported OpenTuring.Theory.NF.Axioms OpenTuring.Theory.ZF.Axioms

open _root_.FirstOrder _root_.FirstOrder.Language
open OpenTuring.Arithmetic.Model OpenTuring.FirstOrder
open OpenTuring.Calculus.Detachment.Model

example {A : Type} [L_arith.Structure A] (model : A ⊨ PA)
    {imp : A → A → A} {basis : A → Prop} {a b : A}
    (major : Proves imp basis (imp a b)) (minor : Proves imp basis a) :
    Proves imp basis b := mp model major minor

example {A : Type} [L_arith.Structure A] (model : A ⊨ PA)
    {imp : A → A → A} {basis P : A → Prop} (defined : Definable1 A P)
    (axioms : ∀ {a}, basis a → P a) (detach : ∀ {a b}, P (imp a b) → P a → P b)
    {goal : A} (proof : Proves imp basis goal) : P goal :=
  eliminate model defined axioms detach proof

example {A : Type} [L_arith.Structure A] (model : A ⊨ PA)
    {P : A → Prop} {base stack value : A}
    (permitted : P value) (above : CantorStack.Above P base stack) :
    CantorStack.Above P base (pairC A value stack) :=
  CantorStack.push model permitted above

run_cmd OTAxiomCheck.check .exact OTAxiomCheck.standard [
  `OpenTuring.Calculus.Detachment.Model.proves_defined,
  `OpenTuring.Calculus.Detachment.Model.mp,
  `OpenTuring.Calculus.Detachment.Model.eliminate,
  `OpenTuring.Calculus.Detachment.ModelHeaders.mp,
  `OpenTuring.Calculus.BinaryImplication.Model.imp_eq,
  `OpenTuring.Arithmetic.Model.CantorStack.defined,
  `OpenTuring.Arithmetic.Model.CantorStack.pop,
  `OpenTuring.Arithmetic.BetaTraces.invariant]
