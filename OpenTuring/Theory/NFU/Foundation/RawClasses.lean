module
public import OpenTuring.Theory.NFU.Foundation.GraphSemantics
public import OpenTuring.Theory.NFU.RawRelationCodes
public import OpenTuring.FirstOrder.FormulaInterpretation.Semantics

/-! The raw codes for represented classes have a fixed source-language
reader. Substituting graph membership into the existing graph formula
reuses the generic predicate-template semantics. The class-code argument
is not restricted to the fixed domain. -/
@[expose] public section
namespace OpenTuring.Theory.NFU.Foundation
open FFL FFL.FirstOrder
open OpenTuring.FirstOrder

def graphInterpretation : FormulaInterpretation language language where
  terms.function {_} symbol := Empty.elim symbol
  relation {k} symbol := match (show RelationSymbol k from symbol) with
    | .equal => “x y. x = y”
    | .member => GraphSyntax.graphMembershipDef
    | .set => GraphSyntax.setDef

def rawRelationDef : Semisentence language 3 := graphInterpretation.translate GraphSyntax.graphAtDef

variable {V : Type u} [Nonempty V] [ambient : Tarski.Structure language V]
variable [Tarski.Structure.Eq language V]
variable (model : NFU.SetModel (setPredicate ambient) (membership ambient))

def graphReading : graphInterpretation.Semantics
    (structureOf (setPredicate ambient) model.GraphMembership) ambient where
  map := id
  surjective x := ⟨x,rfl⟩
  function {_} symbol := Empty.elim symbol
  relation {k} symbol values := by
    cases symbol with
    | equal =>
      change (Semiformula.Evalb values) “x y. x = y” ↔ values 0 = values 1
      simp
    | member => exact (GraphSyntax.graphMembership_defines model).iff values
    | set => exact GraphSyntax.set_defines.iff values

theorem rawRelation_defines :
    Defined (fun v : Fin 3 → V => model.RawRelation (v 0) (v 1) (v 2)) rawRelationDef :=
  .mk fun v => by
    apply ((graphReading model).formula_value GraphSyntax.graphAtDef v Empty.elim).trans
    let := structureOf (setPredicate ambient) model.GraphMembership
    exact GraphSyntax.graphAt_defines.iff v

end OpenTuring.Theory.NFU.Foundation
