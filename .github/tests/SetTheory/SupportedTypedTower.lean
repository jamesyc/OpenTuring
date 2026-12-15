module
import OTAxiomCheck
import OpenTuring.SetTheory.Supported.TypedLowering
import OpenTuring.SetTheory.Supported.TypedExtensionality
import OpenTuring.SetTheory.Supported.TowerSupportBounds
import OpenTuring.SetTheory.Supported.FiniteTypeActions
import OpenTuring.SetTheory.Supported.TowerFrameSelection
import OpenTuring.SetTheory.Supported.MarkedRigidity
import OpenTuring.SetTheory.Supported.DerivativeChainMarkers
import OpenTuring.SetTheory.Supported.TowerChainSingletons

set_option warningAsError true
assert_not_imported OpenTuring.Theory.NF.Axioms OpenTuring.Theory.NFU.Semantics
  OpenTuring.Theory.I0.UltrapowerSemantics OpenTuring.Machine.PartialRun

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Supported
open OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.Actions
open OpenTuring.Logic.Membership

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/- The resulting set is at the middle sort, although its defining formula
uses a parameter at the higher sort and quantifies over the middle sort.
This exercises the singleton-lowering branch, not merely predicative
comprehension at the top sort. -/
example {order : DefinableGlobalWellOrder V} (ladder : ClosedLadder order) (top : Ordinal V)
    (levels : Fin 3 → V) (bounded : ∀ i, levels i ∈ succ (top : V))
    (proper : ∀ i, levels i ≠ 0) (increases : ∀ i : Fin 2, levels i.castSucc ∈ levels i.succ)
    (parameter : V) (parameterIn : parameter ∈ value (Tower.types ladder top) (levels 2)) :
    ∃ object ∈ value (Tower.types ladder top) (levels 1), ∀ x,
      x ∈ objectExtension (Tower.pool ladder top) (Tower.books ladder top)
        (Tower.decoders ladder top) object (levels 0) ↔
      x ∈ value (Tower.types ladder top) (levels 0) ∧
        ∀ y ∈ value (Tower.types ladder top) (levels 1),
          x ∈ objectExtension (Tower.pool ladder top) (Tower.books ladder top)
            (Tower.decoders ladder top) y (levels 0) →
          y ∈ objectExtension (Tower.pool ladder top) (Tower.books ladder top)
            (Tower.decoders ladder top) parameter (levels 1) := by
  let sorts : Fin 1 → Fin 3 := fun _ => 2
  let formula : TypedFormula (Fin.cases (0 : Fin 3) sorts) :=
    .all 1 (.implies (.member (0 : Fin 2).succ 0 rfl)
      (.member 0 (0 : Fin 1).succ.succ rfl))
  have result := Tower.typed_comprehension_unrestricted ladder top levels bounded proper increases
    (0 : Fin 2) formula (fun _ => parameter) (fun _ => parameterIn)
  simp only [formula, sorts, TypedFormula.Holds, SortedFormula.Holds,
    Fin.cases_zero, Fin.cases_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
    typeAt_proper (proper 1)] at result
  simpa only [Fin.castSucc_zero, Fin.succ_zero_eq_one] using result

example {order : DefinableGlobalWellOrder V} (ladder : ClosedLadder order) (top : Ordinal V)
    {levels count object : V} (chain : LevelChain (Tower.pool ladder top) levels count)
    (bounded : znth levels count ∈ succ (top : V)) (proper : znth levels count ≠ 0)
    (member : object ∈ value (Tower.types ladder top) (znth levels count)) :
    ∃ support,
      ClosedFiniteSupport (Tower.pool ladder top) (Tower.books ladder top) (znth levels 0)
        (fun graph => Tower.chainAction ladder top levels count graph object = object) support ∧
      ∀ other,
        ClosedFiniteSupport (Tower.pool ladder top) (Tower.books ladder top) (znth levels 0)
          (fun graph => Tower.chainAction ladder top levels count graph object = object) other →
        support ⊆ other :=
  Tower.chain_least_support_exists ladder top chain bounded proper member

run_cmd OTAxiomCheck.check .subset OTAxiomCheck.standard [
  `OpenTuring.SetTheory.Supported.ProperTypeChain.identity,
  `OpenTuring.SetTheory.Supported.ProperTypeChain.compose,
  `OpenTuring.SetTheory.Supported.ProperTypeChain.pullback_action,
  `OpenTuring.SetTheory.Supported.Tower.typed_comprehension_unrestricted,
  `OpenTuring.SetTheory.Supported.Tower.extensionality_on,
  `OpenTuring.SetTheory.Supported.Tower.common_support_bound,
  `OpenTuring.SetTheory.Supported.Tower.chain_group_action,
  `OpenTuring.SetTheory.Supported.Tower.chain_support_exists,
  `OpenTuring.SetTheory.Supported.Tower.chain_least_support_exists,
  `OpenTuring.SetTheory.Supported.Tower.chain_actions_agree,
  `OpenTuring.SetTheory.Actions.finite_support_union,
  `OpenTuring.SetTheory.Supported.Tower.mixed_chain_closed_support_exists,
  `OpenTuring.SetTheory.Supported.Tower.mixed_chain_least_support_exists,
  `OpenTuring.SetTheory.Supported.selectFamilySupport_spec,
  `OpenTuring.SetTheory.Supported.Tower.mixedFrame_defined,
  `OpenTuring.SetTheory.Supported.Tower.mixedFrame_spec,
  `OpenTuring.SetTheory.Supported.liftChainToken_marked,
  `OpenTuring.SetTheory.Supported.liftChainSupport_marked,
  `OpenTuring.SetTheory.Supported.Tower.singleton_chain_marked_support,
  `OpenTuring.SetTheory.Supported.marked_support_rigidity]
