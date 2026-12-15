module
import Lean
import OpenTuring.Theory.NF.CantorianSets

/-! The optional extension is a composition of independent NF and CS components. -/
set_option warningAsError true

assert_not_imported OpenTuring.Theory.ZF.Axioms Foundation.FirstOrder.Arithmetic.Basic

open Lean in
run_cmd do
  for imported in (← getEnv).allImportedModuleNames do
    if [`OpenTuring.Theory.NFU].any (·.isPrefixOf imported) then
      throwError "NFCS unexpectedly imports {imported}"

open OpenTuring.Logic.Membership
open OpenTuring.Theory.NF
open OpenTuring.SetTheory.Cantorian (IsCantorian IsStronglyCantorian)

example : withCS = OpenTuring.Logic.AxiomSet.adjoin Axiom
    OpenTuring.SetTheory.Cantorian.axiomSentence.formula := rfl

example {V : Type u} (E : V → V → Prop) :
    CSModel E ↔ Nonempty V ∧ Theory.AssignmentValid withCS E :=
  csModel_iff_assignmentValid

example {V : Type u} {E : V → V → Prop} (model : CSModel E) (a : V) :
    IsCantorian E a ↔ IsStronglyCantorian E a :=
  model.cantorian_iff_stronglyCantorian a

example (consistent : Theory.Consistent withCS) : Consistent :=
  nf_consistent_of_withCS consistent

#print axioms OpenTuring.Theory.NF.csModel_iff_assignmentValid
#print axioms OpenTuring.Theory.NF.CSModel.cantorian_iff_stronglyCantorian
