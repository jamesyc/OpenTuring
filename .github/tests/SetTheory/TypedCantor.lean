module
import OTAxiomCheck
import OpenTuring.SetTheory.Graphs.TypedCantor

/-! An arbitrary membership structure uses the guarded diagonal without
assuming extensionality for nonsets, or any particular set theory. -/
set_option warningAsError true
assert_not_imported OpenTuring.SetTheory.Cantorian.Sentence OpenTuring.SetTheory.Cantorian.Extension
assert_not_imported OpenTuring.SetTheory.Membership.Infinity

open OpenTuring.SetTheory.Arithmetic OpenTuring.SetTheory.Cantorian
open OpenTuring.SetTheory.Membership
open OpenTuring.Theory.NF (Definable)

example {V : Type u} {E : V → V → Prop} {S : V → Prop} {a p s : V}
    (comprehend : ∀ {P : V → Prop}, Definable E (fun _ : Fin 1 => 0) (fun args => P (args 0)) →
      ∃ d, S d ∧ ∀ x, E x d ↔ P x)
    (singletons : ∀ {x p q : V}, Pair E x x p → Pair E x x q → p = q)
    (power : ∀ x, E x p ↔ S x ∧ Subset E x a) (image : SingletonImage E a s) :
    ¬Injects E p s := powerset_not_injects_singletonImage comprehend singletons power image

open Lean in
run_cmd do
  for imported in (← getEnv).allImportedModuleNames do
    if [`OpenTuring.Theory, `Foundation, `Mathlib].any (·.isPrefixOf imported) then
      throwError "The neutral diagonal imported a theory or provider module: {imported}"

run_cmd OTAxiomCheck.check .exact OTAxiomCheck.standard [
  `OpenTuring.SetTheory.Membership.powerset_not_injects_singletonImage]
