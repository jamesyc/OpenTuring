module
import OpenTuring.Theory.NF.FiniteAxioms.CoreCompleteness

/-! The external WK22 translation and LK derivations require no CS model. -/
set_option warningAsError true

assert_not_imported OpenTuring.SetTheory.Cantorian.Basic OpenTuring.SetTheory.Cantorian.Sentence
assert_not_imported OpenTuring.SetTheory.Cantorian.Extension OpenTuring.Theory.NF.CantorianSets
assert_not_imported OpenTuring.Theory.NF.FiniteAxioms.Cantorian
assert_not_imported OpenTuring.Theory.NF.FiniteAxioms.Interpretation OpenTuring.Theory.ZF.Axioms
assert_not_imported OpenTuring.Theory.NF.FiniteAxioms.Models OpenTuring.Theory.NF.FiniteAxioms.Derivations

open FFL FFL.FirstOrder
open OpenTuring.Theory.NF.FiniteAxioms

example {A : Type u} (z : A) (ops : Fin 18 → A → A → A) (e m : A → A → Prop)
    (x y : A) : (Signature.ofCore z ops e m).subsetWitness x y = ops 17 x y := rfl

example {A : Type u} (z : A) (ops : Fin 18 → A → A → A) (e m : A → A → Prop)
    (x y : A) : (Signature.ofCore z ops e m).function 18 x y = z := rfl

example (p : OpenTuring.Logic.Membership.Sentence)
    (h : OpenTuring.Theory.NF.Axiom.Derives p.formula) : coreTheory ⊨ translate p :=
  translate_consequence_of_nf_derives p h

example (p : OpenTuring.Logic.Membership.Sentence)
    (h : OpenTuring.Theory.NF.Axiom.Derives p.formula) : coreTheory ⊢ translate p :=
  derives_translate_nf p h

example (h : OpenTuring.Theory.NF.Axiom.Derives .bot) :
    coreTheory ⊢ (⊥ : Sentence language) :=
  nf_refutation_of_refutation h

example (h : Entailment.Consistent coreTheory) : OpenTuring.Theory.NF.Consistent :=
  nf_consistent_of_finite_consistent h

-- Padding all fourteen non-core slots preserves the full WK22 semantics.
example {A : Type u} (s : Signature A) :
    CoreSatisfies (Signature.ofCore s.zero (fun i => s.function ⟨i.val,by omega⟩) s.equal s.member) ↔
      CoreSatisfies s :=
  coreSatisfies_ofCore_iff s

-- Freeze all operational tag values, including the three flag positions.
example :
    [OperationTag.singleton, OperationTag.unordered, OperationTag.inter,
     OperationTag.compl, OperationTag.liftPair, OperationTag.liftSecond,
     OperationTag.liftFirst, OperationTag.rightCylinder, OperationTag.allSlice,
     OperationTag.converse, OperationTag.singletonClass, OperationTag.subsetRelation,
     OperationTag.differenceWitness, OperationTag.first, OperationTag.second,
     OperationTag.extract, OperationTag.sliceWitness, OperationTag.subsetWitness,
     OperationTag.singletonImage, 19, 20,
     21, OperationTag.graph, OperationTag.flag 0,
     OperationTag.flag 1, OperationTag.flag 2, OperationTag.argument0,
     OperationTag.singleton0, OperationTag.argument1, OperationTag.singleton1,
     OperationTag.argument2, OperationTag.singleton2] =
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15,
     16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] := rfl
