module
public import OpenTuring.Theory.NF.ArithmeticFormula.Templates

/-! A fixed, closed membership sentence for every closed named arithmetic
formula. All interpretation parameters are quantified by their canonical
finite-cardinal definitions. Its syntax is independent of any chosen model.
-/
@[expose] public section
namespace OpenTuring.Theory.NF.ArithmeticFormula
open OpenTuring.Logic.Membership UncheckedSetFormula ArithmeticTranslation
open OpenTuring.SetTheory.FiniteCardinal
open OpenTuring.ClassicalProof OpenTuring.ClassicalProof.Arithmetic
variable {V : Type u} {E : V → V → Prop}

def sentenceBuilder (p : PAFormula) : UncheckedSetFormula :=
  someSet fun empty => someSet fun origin => someSet fun domain =>
    both (presentation empty origin domain)
      (templates.formula ![origin,domain] (fun _ => empty) p)

theorem sentenceBuilder_scoped (p : PAFormula) (closed : ∀ i, p.hasFree i = false) :
    Scoped 0 (sentenceBuilder p) := by
  change Scoped 3 (both (presentation 0 1 2) (templates.formula ![1,2] (fun _ => 0) p))
  refine ⟨scope_presentation (by decide) (by decide) (by decide),
    templates.formula_scoped templates_scoped p ![1,2] ?_ (fun _ => 0) ?_⟩
  · intro i
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> decide
  · intro i hi
    rw [closed i] at hi
    cases hi

def sentence (p : PAFormula) (closed : ∀ i, p.hasFree i = false) :
    OpenTuring.Logic.Membership.Sentence :=
  ⟨sentenceBuilder p 0, sentenceBuilder_scoped p closed⟩

theorem closed_formula_read (model : SetModel E) (data : Presentation E)
    (p : PAFormula) (closed : ∀ i, p.hasFree i = false)
    {d : Nat} (ps : Fin 2 → Nat) (params : ∀ i, ps i < d)
    (vars : Nat → Nat) (env values : Nat → V) (default : V)
    (parameterValues : ∀ i, env (ps i) = (![data.zero,data.domain] : Fin 2 → V) i) :
    holds E (templates.formula ps vars p) d env default ↔
      (FiniteArithmetic.system model data).Guarded model p values := by
  let := (FiniteArithmetic.system model data).ambientPAStructure model
  have noFree (i : Nat) (hi : p.hasFree i = true) : False := by
    rw [closed i] at hi
    cases hi
  exact ((templates_read model data).formula p ps params vars
    (fun i hi => (noFree i hi).elim) env values default parameterValues
    (fun i hi => (noFree i hi).elim)).trans
      (guarded_reading (FiniteArithmetic.system model data) model p values)

theorem holds_sentenceBuilder (model : SetModel E) (p : PAFormula)
    (closed : ∀ i, p.hasFree i = false) (env values : Nat → V) (default : V) :
    holds E (sentenceBuilder p) 0 env default ↔
      (FiniteArithmetic.system model model.finitePresentation).Guarded model p values := by
  simp only [sentenceBuilder,holds_someSet,holds_both,
    holds_presentation (by decide : 0 < 3) (by decide : 1 < 3) (by decide : 2 < 3),
    Store.get_set,Store.get_set_other _ _ _ _ (by decide : 0 ≠ 2),
    Store.get_set_other _ _ _ _ (by decide : 0 ≠ 1),
    Store.get_set_other _ _ _ _ (by decide : 1 ≠ 2)]
  have scope : ∀ i : Fin 2, (![1,2] : Fin 2 → Nat) i < 3 := by
    intro i
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> decide
  have reading (data : Presentation E) :
      holds E (templates.formula ![1,2] (fun _ => 0) p) 3
        (Store.set (Store.set (Store.set env 0 data.empty) 1 data.zero) 2 data.domain) default ↔
      (FiniteArithmetic.system model data).Guarded model p values := by
    apply closed_formula_read model data p closed ![1,2] scope (fun _ => 0)
    intro i
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> simp [Store.set]
  constructor
  · rintro ⟨empty,origin,domain,⟨he,hz,hn⟩,truth⟩
    let data : Presentation E := ⟨empty,origin,domain,he,hz,hn⟩
    have result := (reading data).mp truth
    have same := data.unique model.extensional model.finitePresentation
    simpa only [same] using result
  · intro truth
    refine ⟨model.finitePresentation.empty,model.finitePresentation.zero,
      model.finitePresentation.domain,⟨model.finitePresentation.empty_spec,
        model.finitePresentation.zero_spec,model.finitePresentation.natural⟩,?_⟩
    exact (reading model.finitePresentation).mpr truth

theorem eval_sentence (model : SetModel E) (p : PAFormula)
    (closed : ∀ i, p.hasFree i = false) (env values : Nat → V) :
    OpenTuring.Logic.Membership.eval E (sentence p closed).formula env ↔
      (FiniteArithmetic.system model model.finitePresentation).Guarded model p values :=
  (eval_levels (sentenceBuilder p) (sentenceBuilder_scoped p closed)).trans
    (holds_sentenceBuilder model p closed _ values model.finitePresentation.zero)

end OpenTuring.Theory.NF.ArithmeticFormula
