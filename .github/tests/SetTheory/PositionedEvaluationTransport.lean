module
import OTAxiomCheck
import OpenTuring.SetTheory.Recursion.PositionedEvaluationTransport

set_option warningAsError true
assert_not_imported OpenTuring.Theory.NF.Axioms OpenTuring.Theory.NFU.Syntax
  OpenTuring.SetTheory.Cantorian.Basic OpenTuring.SetTheory.Supported.Tower
  OpenTuring.RegisterMachine.Basic

run_cmd OTAxiomCheck.check .exact OTAxiomCheck.standard [
  `OpenTuring.SetTheory.Recursion.PositionedEvaluation.eval_relates,
  `OpenTuring.SetTheory.Recursion.PositionedEvaluation.eval_commutes]

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Recursion.PositionedEvaluation

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Specialize relational transport to edges of actual represented maps.
No external function on all host objects is required by this interface. -/
example (decoder : BinaryDecoder V) (algebra : Algebra V) (context : V)
    (maps : V → V) (mapsDefined : ℒₛₑₜ-function₁[V] maps)
    (defaultEdges : ∀ position ∈ algebra.positions context,
      (⟨algebra.default context position,algebra.default context position⟩ₖ : V) ∈ maps position)
    (selectEdges : ∀ code : Ordinal V, ∀ position ∈ algebra.positions context,
      Ready decoder algebra context code position → ∀ first second first' second',
      (⟨first,first'⟩ₖ : V) ∈ maps (algebra.firstPosition context code position) →
      (⟨second,second'⟩ₖ : V) ∈ maps (algebra.secondPosition context code position) →
      (⟨algebra.select context code position first second,
        algebra.select context code position first' second'⟩ₖ : V) ∈ maps position)
    (code : Ordinal V) {position : V} (inside : position ∈ algebra.positions context) :
    (⟨eval decoder algebra context code position,eval decoder algebra context code position⟩ₖ : V)
      ∈ maps position := by
  let _ := mapsDefined
  apply eval_relates decoder algebra algebra context context
    (fun _ left right => left = right ∧ left ∈ algebra.positions context)
    (by definability)
    (fun _ left _ first second => (⟨first,second⟩ₖ : V) ∈ maps left)
    (by definability)
    (fun _ _ _ related => ⟨related.2,related.1 ▸ related.2⟩)
    (fun _ _ _ related => related.1 ▸ Iff.rfl)
    (fun _ left right related => by
      obtain ⟨rfl,present⟩ := related
      exact defaultEdges left present)
    (fun _ left right related active => by
      obtain ⟨rfl,_⟩ := related
      exact ⟨rfl,active.2.1⟩)
    (fun _ left right related active => by
      obtain ⟨rfl,_⟩ := related
      exact ⟨rfl,active.2.2⟩)
    (fun index left right related active first first' second second' leftEdge rightEdge => by
      obtain ⟨rfl,present⟩ := related
      exact selectEdges index left present active first second first' second' leftEdge rightEdge)
    code ⟨rfl,inside⟩
