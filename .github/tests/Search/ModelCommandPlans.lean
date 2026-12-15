module
import OTAxiomCheck
import OpenTuring.Search.Arithmetic.ModelCommandPlans.Bounds

set_option warningAsError true
assert_not_imported OpenTuring.RegisterMachine.Basic OpenTuring.Theory.NF.Axioms
  OpenTuring.Theory.ZF.Axioms Foundation.FirstOrder.Arithmetic.Basic

open _root_.FirstOrder _root_.FirstOrder.Language
open OpenTuring.Arithmetic.Model OpenTuring.FirstOrder
open OpenTuring.Search.ProofCommands.ModelPlans

example {A : Type} [L_arith.Structure A] (model : A ⊨ PA)
    (gain : A → A) (defined : DefinableFun1 A gain) (height word : A) :
    ∃ rest, Finish gain height word rest := finish_total model defined height word

example {A : Type} [L_arith.Structure A] (model : A ⊨ PA)
    (gain : A → A) (defined : DefinableFun1 A gain) (height word : A)
    (nonzero : height ≠ zeroA A) :
    leA A (remainder model defined height word) (sndC A (sndC A word)) :=
  remainder_le_unread model defined nonzero word

example {A : Type} [L_arith.Structure A] (model : A ⊨ PA)
    (gain : A → A) (defined : DefinableFun1 A gain)
    (growth : ∀ rank, leA A (succA A rank) (gain rank)) (word : A)
    (large : leA A (addA A (sndC A (sndC A word)) (ofNatA A 2)) (fstC A word)) :
    remainder model defined (ofNatA A 1) word = zeroA A :=
  remainder_zero_of_tag model defined growth word large

run_cmd OTAxiomCheck.check .exact OTAxiomCheck.standard [
  `OpenTuring.Arithmetic.Model.Iteration.tail,
  `OpenTuring.Arithmetic.Model.Iteration.fixed_unique,
  `OpenTuring.Search.ProofCommands.ModelPlans.finish_total,
  `OpenTuring.Search.ProofCommands.ModelPlans.finish_unique,
  `OpenTuring.Search.ProofCommands.ModelPlans.remainder_defined,
  `OpenTuring.Search.ProofCommands.ModelPlans.remainder_le_unread,
  `OpenTuring.Search.ProofCommands.ModelPlans.remainder_zero_of_tag]
