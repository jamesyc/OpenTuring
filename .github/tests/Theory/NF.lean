module
import Lean
import OpenTuring.Theory.NF.Semantics

/-! A pure-NF consumer: neither Cantorian definitions nor the CS extension are imported. -/
set_option warningAsError true

assert_not_imported Foundation.FirstOrder.Arithmetic.Basic OpenTuring.Theory.ZF.Axioms
assert_not_imported OpenTuring.Logic.History OpenTuring.SetTheory.Arithmetic.Internal

open Lean in
run_cmd do
  for imported in (← getEnv).allImportedModuleNames do
    if [`OpenTuring.Theory.NFU,
        `OpenTuring.SetTheory.Cantorian,
        `OpenTuring.Theory.NF.Cantorian,
        `OpenTuring.Theory.NF.CantorianSets].any (·.isPrefixOf imported) then
      throwError "NF unexpectedly imports {imported}"

open OpenTuring.Logic.Membership
open OpenTuring.Theory.NF

example : Stratified (.mem 0 1) := ⟨fun i => Int.ofNat i, rfl⟩

example : ¬ Stratified (rename (fun _ => 0) (.mem 0 1)) :=
  not_stratified_self_mem 0

example : ¬ Stratified (Neg (.mem 0 0)) := not_stratified_russell 0

example : Stratified (.and (.all (.mem 0 1)) (.all (.mem 1 0))) := by
  refine ⟨fun _ => 0, ⟨-1, ?_⟩, ⟨1, ?_⟩⟩ <;> rfl

example : Closed (comprehensionSchema 2 (.or (.eq 0 1) (.eq 0 2))) :=
  comprehension_closed (by simp [Bound])

example : SetAxiom (comprehensionSchema 2 (.or (.eq 0 1) (.eq 0 2))) :=
  .inr ⟨2, .or (.eq 0 1) (.eq 0 2), by simp [Bound],
    ⟨fun _ => 0, rfl, rfl⟩, rfl⟩

example {V : Type u} (E : V → V → Prop) :
    SetModel E ↔ Nonempty V ∧ Theory.AssignmentValid Axiom E :=
  setModel_iff_assignmentValid

example {V : Type u} {E : V → V → Prop} (model : SetModel E) :
    ∃ a, ∀ x, E x a := model.universal_exists

#print axioms OpenTuring.Theory.NF.stratifiedAt_rename
#print axioms OpenTuring.Theory.NF.comprehension_closed
#print axioms OpenTuring.Theory.NF.setModel_iff_assignmentValid
