module
public import Berkeley_279.Machine.Bindings
public import Berkeley_279.Machine.Quotient
public import Berkeley_279.Machine.Startup
public import Berkeley_279.Source.Verified
public import Berkeley_279.Search.Correctness
public import Berkeley_279.SetTheory.DirectHullSource
public import Berkeley_279.SetTheory.BerkeleySelfCode
public import Berkeley_279.Interpretation.ZFModel
public import Berkeley_279.Proof.HaltingFormula
public import Berkeley_279.Proof.Independence
public import Berkeley_279.PublishedStatementEquivalence
@[expose] public section

/-!
# Berkeley-279 consistency and independence theorems

This file exports `Berkeley_279.nonhalting_iff_consistency` and
`Berkeley_279.exactClaim`, with the literal-machine computation,
source calculus and set-theory results used by the proofs.
-/

namespace Berkeley_279
open OpenTuring.Machine.Packed

/-- The state count, startup, quotient and proof-enumerator results for
the literal machine. -/
theorem verifiedComputationalComponents :
    Machine.machine.workingStates = 279 ∧
    OpenTuring.PartialRun.advance (OpenTuring.Machine.Packed.step Machine.machine) blank 72604 = some Machine.boot ∧
    (OpenTuring.PartialRun.Halts (OpenTuring.Machine.Packed.step Machine.prequotientMachine) blank ↔ OpenTuring.PartialRun.Halts (OpenTuring.Machine.Packed.step Machine.machine) blank) ∧
    (OpenTuring.PartialRun.Halts (OpenTuring.Machine.Packed.step Machine.machine) blank ↔ OpenTuring.Calculus.CGB2.BeforeAX.Inconsistent Source.extraAxioms) :=
  ⟨Machine.working_states, Machine.blank_to_boot,
    Machine.blank_quotient_halting_iff, Search.blank_halting_iff_inconsistent⟩

/-- An inhabited model of the exact decoded native theory suffices for
nonhalting. Existence of such a model is an explicit hypothesis. -/
theorem machine_nonhalting_of_model {V : Type u} [Nonempty V]
    {mem : V → V → Prop} (model : Interpretation.Model mem) :
    ¬OpenTuring.PartialRun.Halts (OpenTuring.Machine.Packed.step Machine.machine) blank :=
  Search.blank_nonhalting_iff_consistent.mpr (Interpretation.consistent_of_model model)

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory in
/-- An ordinary ZF model satisfying the exact source graph sentence gives
nonhalting through the proved converse interpretation. Model existence and
the graph sentence remain explicit premises. -/
theorem machine_nonhalting_of_ZF_with_graph {V : Type} [SetStructure V] [Nonempty V]
    [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    (graph : OpenTuring.SetTheory.Graph.GraphSentenceMeaning (fun x y : V => x ∈ y)) :
    ¬OpenTuring.PartialRun.Halts (OpenTuring.Machine.Packed.step Machine.machine) blank :=
  machine_nonhalting_of_model (Interpretation.model_of_ZF_with_graph graph)

end Berkeley_279
