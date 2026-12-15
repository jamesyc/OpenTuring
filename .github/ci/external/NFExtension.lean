module
import Lean
import OpenTuring.Logic.Membership.Extensions
import OpenTuring.Theory.NF.Semantics

set_option warningAsError true

open Lean in
run_cmd do
  for imported in (← getEnv).allImportedModuleNames do
    if [`OpenTuring.Theory.NFU, `OpenTuring.Theory.ZF, `OpenTuring.SetTheory.Cantorian,
        `OpenTuring.Theory.NF.Cantorian, `OpenTuring.Theory.NF.CantorianSets].any
        (·.isPrefixOf imported) then
      throwError "pure NF extension unexpectedly imports {imported}"

namespace FutureConsumer

open OpenTuring.Logic.Membership
open OpenTuring.Theory.NF

def nfWith (extra : Sentence) : Theory :=
  OpenTuring.Logic.AxiomSet.adjoin Axiom extra.formula

theorem nfWith_models_iff {V : Type u} (E : V → V → Prop) (inhabited : Nonempty V)
    (extra : Sentence) :
    Theory.AssignmentValid (nfWith extra) E ↔ SetModel E ∧ ∀ env, eval E extra.formula env := by
  rw [nfWith, Theory.assignmentValid_adjoin_iff]
  exact and_congr ⟨SetModel.of_assignmentValid inhabited, SetModel.assignmentValid⟩ Iff.rfl

example {V : Type u} {E : V → V → Prop} (inhabited : Nonempty V) (extra : Sentence)
    (h : Theory.AssignmentValid (nfWith extra) E) :
    ∃ a, ∀ x, E x a :=
  ((nfWith_models_iff E inhabited extra).mp h).1.universal_exists

end FutureConsumer
