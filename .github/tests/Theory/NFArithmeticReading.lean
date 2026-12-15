module
import OpenTuring.Theory.NF.ArithmeticSoundness

set_option warningAsError true
assert_not_imported OpenTuring.SetTheory.Cantorian.Sentence OpenTuring.SetTheory.Cantorian.Extension
assert_not_imported OpenTuring.Theory.NF.CantorianSets OpenTuring.Theory.ZF.Axioms

open _root_.FirstOrder _root_.FirstOrder.Language
open OpenTuring.Theory.NF OpenTuring.Arithmetic.Model
open OpenTuring.ClassicalProof.Arithmetic
open OpenTuring.Logic.Membership

-- This consumer supplies only a pure NF model: no Cantorian axiom, chart,
-- arithmetic structure, or arithmetic induction is an input.
example {V : Type u} {E : V → V → Prop} (model : SetModel E) :
    letI := model.canonicalNaturals.paStructure model
    PAM model.canonicalNaturals.Carrier ⊨ PA :=
  model.canonicalNaturals_paModel

example {V : Type u} {E : V → V → Prop} (model : SetModel E)
    (p : L_arith.Sentence) (env : Nat → V) :
    letI := model.canonicalNaturals.paStructure model
    eval E (arithmeticSentence p).formula env ↔
      PAM model.canonicalNaturals.Carrier ⊨ p :=
  arithmeticSentence_eval model p env

example (T : OpenTuring.Logic.Membership.Theory) (sound : SigmaOneSound T) :
    T.Consistent := sound.consistent
