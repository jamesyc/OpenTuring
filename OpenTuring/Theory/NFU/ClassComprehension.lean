module
public import OpenTuring.Theory.NFU.RelationTraces
public import OpenTuring.Theory.NFU.GraphClassRepresentation

/-! Coherent graph representatives for first-order classes with represented
class parameters. Formula semantics uses the existing relational syntax and
quantifies only over sets in the fixed domain. -/
@[expose] public section
namespace OpenTuring.Theory.NFU.SetModel
open OpenTuring.SetTheory.Cantorian
open OpenTuring.Logic.Membership
open OpenTuring.SquareRepresentation
open NF (Definable)
variable {V : Type u} {S : V → Prop} {E : V → V → Prop} [Nonempty V]
variable (model : SetModel S E) (cs : Axiom E)
include cs

theorem fixed_class_comprehension {n : Nat} (p : RelationFormula model.FixedRelation)
    (bound : p.Bound (n+1)) (parameters : Fin n → model.FixedPoint) :
    ∃representative, model.IsGraphType representative ∧ ∀x : model.FixedPoint,
      model.GraphMembership x.val representative ↔ RelationFormula.eval
        (FixedRelation.square (model := model) cs) p
        (ScopedFormula.extendEnv (Fin.cases x parameters) model.fixedEmpty) := by
  obtain ⟨P,defined,meaning⟩ := model.tupleTrace_unary_reader
    (model.tupleTrace_relationFormula cs (FixedRelation.square cs) (fun a => a.defined) p bound) parameters
  obtain ⟨representative,typeRepresentative,reading⟩ := model.graph_class_representation_of_definable defined
  exact ⟨representative,typeRepresentative,fun x => (reading x.val x.property).trans (meaning x)⟩

/-- Every first-order binary definition with finitely many fixed parameters
is one of the actual extensional classes in the square context. -/
theorem fixed_relation_comprehension (parameters : List model.FixedPoint)
    (p : RelationFormula model.FixedRelation) (bound : p.Bound (parameters.length+2)) :
    ∃r : model.FixedRelation, ∀x y, r.holds x y ↔ RelationFormula.eval
      (FixedRelation.square (model := model) cs) p (parameterEnv parameters x y) := by
  let predicate := fun x y => RelationFormula.eval (FixedRelation.square (model := model) cs)
    p (parameterEnv parameters x y)
  have defined : model.FixedDefinable predicate := model.fixed_binaryFormula_defined cs
    ⟨parameters,p,bound,fun _ _ => Iff.rfl⟩
  exact ⟨⟨predicate,defined⟩,fun _ _ => Iff.rfl⟩

end OpenTuring.Theory.NFU.SetModel
