module
import OpenTuring.Theory.NFU.ClassComprehension

/-! Class comprehension is independent of the optional Infinity and ZF
assembly modules. It uses the actual graph-rank and CS constructions. -/
set_option warningAsError true
assert_not_imported OpenTuring.Theory.NFU.Infinity OpenTuring.Theory.NFU.FixedZF
assert_not_imported OpenTuring.Theory.ZF.Axioms Foundation.FirstOrder.SetTheory.ZF.Model

open OpenTuring.Theory
open OpenTuring.SquareRepresentation
variable {V : Type} {S : V → Prop} {E : V → V → Prop} [Nonempty V]
variable (model : NFU.SetModel S E) (cs : OpenTuring.SetTheory.Cantorian.Axiom E)

example : SquareContext (NFU.SetModel.FixedRelation.algebra (model := model) cs) model.FixedPoint :=
  model.fixedSquareContext cs

example {n : Nat} (p : RelationFormula model.FixedRelation) (bound : p.Bound (n+1))
    (parameters : Fin n → model.FixedPoint) :
    ∃representative, model.IsGraphType representative ∧ ∀x : model.FixedPoint,
      model.GraphMembership x.val representative ↔ RelationFormula.eval
        (NFU.SetModel.FixedRelation.square (model := model) cs) p
        (OpenTuring.Logic.Membership.ScopedFormula.extendEnv (Fin.cases x parameters) model.fixedEmpty) :=
  model.fixed_class_comprehension cs p bound parameters

#print axioms OpenTuring.Theory.NFU.SetModel.fixed_class_comprehension
