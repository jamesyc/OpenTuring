module
import OTAxiomCheck
import OpenTuring.Theory.NFU.RawRelationCodes

/-! A client supplying only core NFU and a homogeneous reader. In particular
no extension of the source theory has to provide fixed-domain projection. -/
set_option warningAsError true
assert_not_imported OpenTuring.Theory.NFU.GraphRanks OpenTuring.Theory.NFU.GraphProjection
assert_not_imported OpenTuring.SetTheory.Cantorian.Basic OpenTuring.Theory.NFU.CantorianRanks
assert_not_imported OpenTuring.Theory.NFU.GraphOverspill OpenTuring.Theory.NFU.FixedSchemas
assert_not_imported OpenTuring.Theory.NFU.FixedInfinity OpenTuring.Theory.NFU.FixedZF
assert_not_imported OpenTuring.Theory.NF.Semantics
assert_not_imported OpenTuring.Theory.NF.PA
assert_not_imported OpenTuring.Theory.NFU.Foundation.Syntax

section
open OpenTuring.Theory
variable {V : Type u} {S : V → Prop} {E : V → V → Prop} [Nonempty V]
variable (model : NFU.SetModel S E)

example {P : V → Prop}
    (defined : NF.Definable E (fun _ : Fin 1 => 0) (fun args => P (args 0))) :
    ∃w, model.IsGraphType w ∧ ∀x, model.GraphFixed x → (model.GraphMembership x w ↔ P x) :=
  model.graph_class_representation_of_definable defined

example {n : Nat} {P : (Fin n → model.FixedPoint) → Prop} (trace : model.TupleTrace n P) :
    ∃w, model.IsGraphType w ∧ ∀args, model.GraphMembership (model.fixedTuple n args).val w ↔ P args :=
  model.tupleTrace_class_representation_core trace

example (r : model.FixedRelation) : ∃code, model.IsGraphType code ∧ model.fixedRelationOfCode code = r :=
  model.fixedRelation_code_exists_core r

example (P : model.FixedRelation → Prop) :
    (∀r, P r) ↔ ∀code, P (model.fixedRelationOfCode code) :=
  model.forall_fixedRelation_iff_core P

example (P : model.FixedRelation → Prop) :
    (∃r, P r) ↔ ∃code, P (model.fixedRelationOfCode code) :=
  model.exists_fixedRelation_iff_core P

end

section
open OpenTuring.Theory.NFU
variable {V : Type} {S : V → Prop} {E : V → V → Prop} [Nonempty V]
variable (model : SetModel S E)

example (r : model.FixedRelation) : ∃code, model.fixedRelationOfCode code = r :=
  model.fixedRelationOfCode_surjective_core r

example (P : model.FixedRelation → Prop) :
    (∀r, P r) ↔ ∀code, P (model.fixedRelationOfCode code) := model.forall_fixedRelation_iff_core P

example (P : model.FixedRelation → Prop) :
    (∃r, P r) ↔ ∃code, P (model.fixedRelationOfCode code) := model.exists_fixedRelation_iff_core P

end

run_cmd OTAxiomCheck.check .exact OTAxiomCheck.standard [
  `OpenTuring.Theory.NFU.SetModel.graph_class_representation_of_definable,
  `OpenTuring.Theory.NFU.SetModel.tupleTrace_class_representation_core,
  `OpenTuring.Theory.NFU.SetModel.fixedRelation_code_exists_core,
  `OpenTuring.Theory.NFU.SetModel.fixedRelationOfCode_surjective_core,
  `OpenTuring.Theory.NFU.SetModel.forall_fixedRelation_iff_core,
  `OpenTuring.Theory.NFU.SetModel.exists_fixedRelation_iff_core]
