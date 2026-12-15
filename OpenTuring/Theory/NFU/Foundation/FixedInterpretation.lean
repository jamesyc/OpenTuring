module
public import OpenTuring.Theory.NFU.Foundation.GraphSemantics
public import OpenTuring.Theory.NFU.Foundation.Theory
public import OpenTuring.Theory.NFU.FoundationMembership
public import OpenTuring.FirstOrder.DirectTranslation.Reading

/-! A fixed syntactic interpretation of the graph-type fixed domain in
the pure NFU source language. Its model is exactly the already constructed
FixedPoint carrier. Optional axioms for that carrier belong to later files. -/
@[expose] public section
namespace OpenTuring.Theory.NFU.Foundation
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.FirstOrder

def fixedTemplates : DirectTemplates language ℒₛₑₜ where
  domain := ⟨GraphSyntax.graphFixedDef⟩
  rel {k} symbol := match (show Language.Set.Rel k from symbol) with
    | .eq => ⟨“x y. x = y”⟩
    | .mem => ⟨GraphSyntax.graphMembershipDef⟩
  func {_} symbol := Empty.elim symbol

theorem fixedTemplates_wellDefined : fixedTemplates.WellDefinedIn theory := by
  constructor
  · apply Theory.Proof.complete_on_eq_models.{0,0}
    intro V inhabited ambient equality axioms
    let model := models_theory_iff.mp axioms
    obtain ⟨empty,fixed,_⟩ := model.fixedEmpty_exists
    have existsFixed : ∃ x : V, GraphSyntax.graphFixedDef.Evalb ![x] :=
      ⟨empty, (GraphSyntax.graphFixed_defines model |>.iff ![empty]).mpr fixed⟩
    simpa [models_iff, fixedTemplates, Semiformula.Operator.operator] using existsFixed
  · intro k symbol
    exact Empty.elim symbol
  · apply Theory.Proof.complete_on_eq_models.{0,0}
    intro V inhabited ambient equality axioms
    simp [models_iff, fixedTemplates, Semiformula.Operator.operator]

def fixedInterpretation : DirectTranslation theory ℒₛₑₜ :=
  .ofWellDefined fixedTemplates fixedTemplates_wellDefined

variable {V : Type u} [Nonempty V] [ambient : Tarski.Structure language V]
variable [Tarski.Structure.Eq language V]
variable (model : NFU.SetModel (setPredicate ambient) (membership ambient))

def fixedReading : fixedInterpretation.toTemplates.ModelReading V model.FixedPoint where
  embed := ⟨Subtype.val, fun _ _ same => Subtype.ext same⟩
  domain x := (GraphSyntax.graphFixed_defines model |>.iff ![x]).trans
    ⟨fun fixed => ⟨⟨x,fixed⟩,rfl⟩,fun ⟨point,same⟩ => same ▸ point.property⟩
  relation {k} symbol values := by
    cases symbol with
    | eq =>
      change _ ↔ values 0 = values 1
      simp [fixedInterpretation, DirectTranslation.ofWellDefined, DirectTranslation.toTemplates,
        fixedTemplates, Semiformula.Operator.val, Semiformula.Operator.Eq.sentence_eq,
        Function.comp_def]
    | mem => exact (GraphSyntax.graphMembership_defines model).iff (Subtype.val ∘ values)
  function {_} symbol := Empty.elim symbol

theorem fixed_translate_eval {ξ : Type*} {n : Nat} (p : Semiformula ℒₛₑₜ ξ n)
    (bound : Fin n → model.FixedPoint) (free : ξ → model.FixedPoint) :
    (fixedInterpretation.translate p).Eval (Subtype.val ∘ bound) (Subtype.val ∘ free) ↔
      p.Eval bound free := by
  let : V↓[language] ⊧* theory := models_theory_iff.mpr model
  exact fixedInterpretation.eval_of_reading (fixedReading model) p bound free

theorem fixed_translate_evalb {n : Nat} (p : SetTheorySemisentence n)
    (bound : Fin n → model.FixedPoint) :
    (fixedInterpretation.translate p).Evalb (Subtype.val ∘ bound) ↔ p.Evalb bound := by
  let : V↓[language] ⊧* theory := models_theory_iff.mpr model
  exact fixedInterpretation.evalb_of_reading (fixedReading model) p bound

theorem fixed_translate_one (p : SetTheorySemisentence 1) (x : model.FixedPoint) :
    (fixedInterpretation.translate p).Evalb ![x.val] ↔ p.Evalb ![x] := by
  let : V↓[language] ⊧* theory := models_theory_iff.mpr model
  exact fixedInterpretation.evalb_one_of_reading (fixedReading model) p x

theorem fixed_translate_two (p : SetTheorySemisentence 2) (x y : model.FixedPoint) :
    (fixedInterpretation.translate p).Evalb ![x.val,y.val] ↔ p.Evalb ![x,y] := by
  let : V↓[language] ⊧* theory := models_theory_iff.mpr model
  exact fixedInterpretation.evalb_two_of_reading (fixedReading model) p x y

end OpenTuring.Theory.NFU.Foundation
