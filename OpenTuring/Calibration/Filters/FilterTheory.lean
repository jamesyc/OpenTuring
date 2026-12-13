module
public import OpenTuring.Calibration.Filters.FilterLanguage
public import OpenTuring.RelationAlgebra.Ultrafilter
@[expose] public section

namespace OpenTuring.Calibration

open OpenTuring.Calculus.RelationEquations

open FFL FFL.FirstOrder Manifest RelationLaws
open Term

def unitOp : Semiterm.Const FilterLanguage :=
  Semiterm.fn (FunctionSymbol.constant .I)

def meetOp : Semiterm.Operator FilterLanguage 2 :=
  ⟨embedTerm Semiterm.bvar (meet (.var 0) (.var 1))⟩

def complementOp : Semiterm.Operator FilterLanguage 1 :=
  Semiterm.fn FunctionSymbol.complement

def chosenOp : Semiformula.Operator FilterLanguage 1 :=
  ⟨Semiformula.rel RelationSymbol.chosen Semiterm.bvar⟩

def inclusionOp : Semiformula.Operator FilterLanguage 2 :=
  ⟨“a b. !meetOp.term a b = a”⟩

def topTerm {V : Type} : Term V :=
  neg (meet (neg (const .I)) (neg (neg (const .I))))

def zeroOp : Semiterm.Const FilterLanguage :=
  ⟨embedTerm Semiterm.bvar (neg topTerm)⟩

def supportedDifferenceFor (chosen : Semiformula.Operator FilterLanguage 1) (a b : Constant) : FFL.FirstOrder.Sentence FilterLanguage :=
  let t : Term Empty := meet (const .I) (product (meet (const a) (neg (const b))) topTerm)
  chosen.operator ![embedTerm Empty.elim t]

abbrev supportedDifference := supportedDifferenceFor chosenOp

/-- The six ultrafilter laws and the support of a separating edge. -/
def filterSentenceFor (chosen : Semiformula.Operator FilterLanguage 1)
    (left right : Constant) : FFL.FirstOrder.Sentence FilterLanguage :=
  (“(∀ x, !chosen.sentence x → !inclusionOp.sentence x (!unitOp)) ∧ !chosen.sentence (!unitOp) ∧ ¬!chosen.sentence (!zeroOp) ∧
    (∀ x y, !chosen.sentence x → !inclusionOp.sentence x y → !inclusionOp.sentence y (!unitOp) → !chosen.sentence y) ∧
    (∀ x y, !chosen.sentence x → !chosen.sentence y → !chosen.sentence (!meetOp.term x y)) ∧
    (∀ x, !inclusionOp.sentence x (!unitOp) → !chosen.sentence x ∨ !chosen.sentence (!meetOp.term (!unitOp) (!complementOp.term x))) ∧
    (!(supportedDifferenceFor chosen left right) ∨ !(supportedDifferenceFor chosen right left))” : FFL.FirstOrder.Sentence FilterLanguage)

abbrev filterSentence := filterSentenceFor chosenOp .D .J

/-- Choose the filter condition and the equations used alongside it. -/
structure FilterTheoryConfig where
  selection : FFL.FirstOrder.Sentence FilterLanguage
  equations : List Equation

def FilterTheoryConfig.axioms (config : FilterTheoryConfig) : List (FFL.FirstOrder.Sentence FilterLanguage) :=
  config.selection :: config.equations.map equationSentence

def FilterTheoryConfig.theory (config : FilterTheoryConfig) : FFL.FirstOrder.Theory FilterLanguage :=
  𝗘𝗤 FilterLanguage ∪ {φ | φ ∈ config.axioms}

def precedingFilterTheory : FilterTheoryConfig where
  selection := filterSentence
  equations := Manifest.preceding

/-- The finite auxiliary theory. Its language supplies no additional
set-theoretic axioms. -/
abbrev filterTheory : FFL.FirstOrder.Theory FilterLanguage := precedingFilterTheory.theory

instance (config : FilterTheoryConfig) : 𝗘𝗤 FilterLanguage ⪯ config.theory :=
  FFL.Entailment.WeakerThan.ofSubset fun _ => Or.inl

section Meaning

variable {A : Type} [Tarski.Structure FilterLanguage A] [Nonempty A] [Tarski.Structure.Eq FilterLanguage A]

local notation "M" => algebraOf A

/-- Interpret the selection condition as membership in a filter. -/
def selectedBy (chosen : Semiformula.Operator FilterLanguage 1) (value : A) : Prop :=
  chosen.sentence.Evalb ![value]

omit [Nonempty A] [Tarski.Structure.Eq FilterLanguage A] in
private theorem chosenSentence_eval (chosen : Semiformula.Operator FilterLanguage 1)
    (values : Fin 1 → A) :
    chosen.sentence.Evalb values ↔ selectedBy chosen (values 0) := by
  rw [Matrix.fun_eq_vec_one values]
  rfl

omit [Nonempty A] in
private theorem equalitySentence_eval (values : Fin 2 → A) :
    (Semiformula.Operator.Eq.eq (L := FilterLanguage)).sentence.Evalb values ↔ values 0 = values 1 :=
  Tarski.Structure.eq_iff_eq

omit [Tarski.Structure.Eq FilterLanguage A] in
theorem supportedDifferenceFor_eval (chosen : Semiformula.Operator FilterLanguage 1)
    (a b : Constant) :
    A↓[FilterLanguage] ⊧ supportedDifferenceFor chosen a b ↔
      selectedBy chosen (support (M) ((M).inf ((M).constant a) ((M).neg ((M).constant b)))) := by
  simp [supportedDifferenceFor,models_iff,chosenSentence_eval,Semiformula.Operator.val,
    Function.comp_def,Matrix.constant_eq_singleton,
    embedTerm_eval,support,topTerm,MeredithLaws.top,MeredithLaws.sup,Manifest.meet,Algebra.eval,Algebra.inf]

omit [Tarski.Structure.Eq FilterLanguage A] in
private theorem supportedDifference_at (chosen : Semiformula.Operator FilterLanguage 1) (a b : Constant) (v : Fin 0 → A) :
    (supportedDifferenceFor chosen a b).Evalb v ↔
      selectedBy chosen (support (M) ((M).inf ((M).constant a) ((M).neg ((M).constant b)))) := by
  have equal : v = ![] := funext fun i => i.elim0
  rw [equal]
  exact supportedDifferenceFor_eval chosen a b

theorem filterSentenceFor_eval (chosen : Semiformula.Operator FilterLanguage 1) (left right : Constant) :
    A↓[FilterLanguage] ⊧ filterSentenceFor chosen left right ↔
      ∃ F : SubidentityUltrafilter (M), F.member = selectedBy chosen ∧
      (F.member (support (M) ((M).inf ((M).constant left) ((M).neg ((M).constant right)))) ∨
       F.member (support (M) ((M).inf ((M).constant right) ((M).neg ((M).constant left))))) := by
  have laws : A↓[FilterLanguage] ⊧ filterSentenceFor chosen left right ↔
      (∀ x, selectedBy chosen x → (M).le x ((M).constant .I)) ∧
      selectedBy chosen ((M).constant .I) ∧ ¬selectedBy chosen (M).zero ∧
      (∀ x y, selectedBy chosen x → (M).le x y → (M).le y ((M).constant .I) → selectedBy chosen y) ∧
      (∀ x y, selectedBy chosen x → selectedBy chosen y → selectedBy chosen ((M).inf x y)) ∧
      (∀ x, (M).le x ((M).constant .I) → selectedBy chosen x ∨
        selectedBy chosen ((M).inf ((M).constant .I) ((M).neg x))) ∧
      (selectedBy chosen (support (M) ((M).inf ((M).constant left) ((M).neg ((M).constant right)))) ∨
       selectedBy chosen (support (M) ((M).inf ((M).constant right) ((M).neg ((M).constant left))))) := by
    simp [filterSentenceFor,models_iff,chosenSentence_eval,zeroOp,unitOp,meetOp,complementOp,inclusionOp,
      equalitySentence_eval,Semiformula.eval_rew,Semiterm.val_rew,Semiterm.Operator.operator,Semiformula.Operator.operator,
      Function.comp_def,Empty.eq_elim,Matrix.comp_vecCons',Matrix.empty_eq,Matrix.constant_eq_singleton,
      Semiterm.fn,symbol_value,embedTerm_eval,Manifest.meet,MeredithLaws.Le,MeredithLaws.bottom,MeredithLaws.top,
      MeredithLaws.sup,topTerm,Algebra.eval,Algebra.inf,algebraOf,support,supportedDifference_at]
  rw [laws]
  constructor
  · rintro ⟨sub,unit,nozero,up,closed,split,hit⟩
    exact ⟨⟨selectedBy chosen,fun {_} h => sub _ h,unit,nozero,
      fun {_ _} => up _ _,fun {_ _} => closed _ _,split⟩,rfl,hit⟩
  · rintro ⟨F,he,hit⟩
    rw [← he]
    exact ⟨fun _ h => F.subunit h,F.unit_mem,F.zero_not_mem,
      fun _ _ => F.filter_up,fun _ _ => F.filter_inf,F.decide_piece,hit⟩

omit [Tarski.Structure.Eq FilterLanguage A] in
theorem supportedDifference_eval (a b : Constant) :
    A↓[FilterLanguage] ⊧ supportedDifference a b ↔
      chosenOf A (support (M) ((M).inf ((M).constant a) ((M).neg ((M).constant b)))) :=
  supportedDifferenceFor_eval chosenOp a b

theorem filterSentence_eval :
    A↓[FilterLanguage] ⊧ filterSentence ↔
      ∃ F : SubidentityUltrafilter (M), F.member = chosenOf A ∧
      (F.member (support (M) ((M).inf ((M).constant .D) ((M).neg ((M).constant .J)))) ∨
       F.member (support (M) ((M).inf ((M).constant .J) ((M).neg ((M).constant .D))))) :=
  filterSentenceFor_eval chosenOp .D .J

theorem equations_of_config_model (config : FilterTheoryConfig)
    (model : A↓[FilterLanguage] ⊧* config.theory) :
    (M).Models config.equations := by
  intro e he
  have ax : equationSentence e ∈ config.theory := Or.inr
    (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨e,he,rfl⟩))
  exact (equationSentence_eval e).mp (models_theory_iff.mp model _ ax)

theorem equations_of_filter_model (model : A↓[FilterLanguage] ⊧* filterTheory) :
    (M).Models preceding := equations_of_config_model precedingFilterTheory model

theorem ultrafilter_of_filter_model (model : A↓[FilterLanguage] ⊧* filterTheory) :
    ∃ F : SubidentityUltrafilter (M), F.member = chosenOf A ∧
      (F.member (support (M) ((M).inf ((M).constant .D) ((M).neg ((M).constant .J)))) ∨
        F.member (support (M) ((M).inf ((M).constant .J) ((M).neg ((M).constant .D))))) :=
  filterSentence_eval.mp (models_theory_iff.mp model filterSentence (Or.inr List.mem_cons_self))

end Meaning
end OpenTuring.Calibration
