module
import OTAxiomCheck
import OpenTuring.SetTheory.Order.CanonicalIndexTables

set_option warningAsError true
assert_not_imported OpenTuring.Theory.NF.Axioms OpenTuring.Theory.NFU.Syntax
  OpenTuring.SetTheory.Cantorian.Basic OpenTuring.SetTheory.Supported.Tower
  OpenTuring.RegisterMachine.Basic

run_cmd OTAxiomCheck.check .exact OTAxiomCheck.standard [
  `OpenTuring.SetTheory.Order.CanonicalIndexTables.table_defined,
  `OpenTuring.SetTheory.Order.CanonicalIndexTables.table_entry,
  `OpenTuring.SetTheory.Order.CanonicalIndexTables.table_isFunction,
  `OpenTuring.SetTheory.Order.CanonicalIndexTables.table_value,
  `OpenTuring.SetTheory.Order.CanonicalIndexTables.admitted_defined,
  `OpenTuring.SetTheory.Order.CanonicalIndexTables.named_index_of_admitted_eq,
  `OpenTuring.SetTheory.Order.CanonicalIndexTables.named_index_of_admitted_agreement,
  `OpenTuring.SetTheory.Order.CanonicalIndexTables.index_bounded,
  `OpenTuring.SetTheory.Order.CanonicalIndexTables.table_bounded]

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Order.CanonicalIndexTables

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- The graph is constructed by Replacement. Its entries are canonical
indices in an actual supplied target, for every internally bounded key. -/
example (order : DefinableGlobalWellOrder V) (context cutoff term setTerm : V)
    (termIn : term ∈ cutoff) (setIn : setTerm ∈ cutoff) (inside : term ∈ context) :
    let data : Data V := ⟨fun _ term => term,fun context _ => context,
      Language.DefinableFunction.projection 1,Language.DefinableFunction.projection 0⟩
    value (table order data context cutoff) (⟨term,setTerm⟩ₖ : V) = CanonicalEnumeration.index order context term := by
  dsimp only
  exact table_value order _ termIn setIn inside
