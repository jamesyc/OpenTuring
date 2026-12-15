module
public import OpenTuring.Theory.NF.ArithmeticFormula.Sentence
public import OpenTuring.Theory.NF.PABackend
public import OpenTuring.ClassicalProof.Arithmetic.TranslationScope

/-! A uniform, model-independent interpretation of closed arithmetic sentences
in pure NF. The interpreted numbers are the canonical Frege finite cardinals.
The semantic theorem ranges over every internal number of an arbitrary NF
model, without an external standardness or well-foundedness hypothesis. -/
@[expose] public section
namespace OpenTuring.Theory.NF
open _root_.FirstOrder _root_.FirstOrder.Language
open OpenTuring.Logic.Membership
open OpenTuring.Arithmetic.Model
open OpenTuring.ClassicalProof.Arithmetic
open OpenTuring.ClassicalProof.Arithmetic.Translation
variable {V : Type u} {E : V → V → Prop}

/-- The Peano system obtained from the uniquely specified finite-cardinal
presentation. Its PA axioms are derived from pure NF. -/
noncomputable def SetModel.canonicalNaturals (model : SetModel E) : NaturalSystem E :=
  FiniteArithmetic.system model model.finitePresentation

/-- A fixed closed membership sentence. Its syntax contains no model choices
and requires no Cantorian-set axiom. -/
def arithmeticSentence (p : L_arith.Sentence) : Sentence :=
  ArithmeticFormula.sentence (bfToPA p) (sentenceToPA_closed p)

/-- The actual membership formula reads the bounded arithmetic sentence in
the constructed PA model, including all of its nonstandard numbers. -/
theorem arithmeticSentence_eval (model : SetModel E) (p : L_arith.Sentence)
    (env : Nat → V) :
    letI := model.canonicalNaturals.paStructure model
    eval E (arithmeticSentence p).formula env ↔
      PAM model.canonicalNaturals.Carrier ⊨ p := by
  let natural := model.canonicalNaturals
  let := natural.paStructure model
  let values : Nat → natural.Carrier := fun _ => ⟨natural.zero,natural.zero_mem⟩
  exact (ArithmeticFormula.eval_sentence model (bfToPA p) (sentenceToPA_closed p)
    env (fun i => (values i).val)).trans (natural.guarded_bounded model p values)

theorem SetModel.canonicalNaturals_paModel (model : SetModel E) :
    letI := model.canonicalNaturals.paStructure model
    PAM model.canonicalNaturals.Carrier ⊨ OpenTuring.Arithmetic.Model.PA :=
  model.canonicalNaturals.bounded_paModel model

end OpenTuring.Theory.NF
