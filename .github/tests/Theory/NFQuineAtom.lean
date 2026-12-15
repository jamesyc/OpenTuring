module
import Lean
import OpenTuring.Theory.NF.Semantics
import OpenTuring.Logic.Membership.Extensions
import OpenTuring.Logic.Membership.ScopedFormula

/-! Add a different closed sentence to pure NF. No existence, consistency,
independence or finite-presentation result is assumed for this extension. -/
set_option warningAsError true
assert_not_imported OpenTuring.Theory.ZF.Axioms

open Lean in
run_cmd do
  for imported in (← getEnv).allImportedModuleNames do
    if [`OpenTuring.Theory.NFU,
        `OpenTuring.SetTheory.Cantorian,
        `OpenTuring.Theory.NF.Cantorian,
        `OpenTuring.Theory.NF.CantorianSets].any (·.isPrefixOf imported) then
      throwError "NFQuineAtom unexpectedly imports {imported}"

open OpenTuring.Logic.Membership
open OpenTuring.Theory.NF

namespace NFQuineAtom

/-- A set whose sole member is itself. This is an extra sentence,
not an instance of stratified comprehension. -/
def sentence : Sentence :=
  ScopedFormula.someSet fun a =>
    ScopedFormula.every fun x =>
      (ScopedFormula.mem x a.weaken).iff (ScopedFormula.eq x a.weaken)

def extended : Theory := OpenTuring.Logic.AxiomSet.adjoin Axiom sentence.formula

example {p : Formula} (h : extended p) : Closed p :=
  h.elim axiom_closed (fun same => same.symm ▸ sentence.bound)

variable {V : Type u} (E : V → V → Prop)

theorem meaning (env : Nat → V) :
    eval E sentence.formula env ↔ ∃ a, ∀ x, E x a ↔ x = a := by
  change (∃ a, ∀ x, (E x a → x = a) ∧ (x = a → E x a)) ↔ _
  simp only [iff_def]

theorem models_iff :
    (Nonempty V ∧ Theory.AssignmentValid extended E) ↔
      SetModel E ∧ ∃ a, ∀ x, E x a ↔ x = a := by
  constructor
  · rintro ⟨inhabited, valid⟩
    have both := (Theory.assignmentValid_adjoin_iff_of_eval_iff Axiom sentence.formula E
      inhabited (meaning E)).mp valid
    exact ⟨SetModel.of_assignmentValid inhabited both.1, both.2⟩
  · rintro ⟨model, extra⟩
    exact ⟨model.nonempty, (Theory.assignmentValid_adjoin_iff_of_eval_iff Axiom sentence.formula E
      model.nonempty (meaning E)).mpr ⟨model.assignmentValid, extra⟩⟩

#print axioms models_iff
end NFQuineAtom
