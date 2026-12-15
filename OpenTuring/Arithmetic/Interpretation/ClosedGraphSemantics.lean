module
public import OpenTuring.Arithmetic.Interpretation.ClosedGraphs

/-! Exact model reading of literal closed arithmetic term-graph formulas.
The marker is an independent ambient parameter; only the term's numeric
arguments are required to belong to the interpreted domain. -/
@[expose] public section
namespace OpenTuring.Arithmetic.Interpretation
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic OpenTuring.FirstOrder
variable {Host : Language} {P : DirectTemplates Host ℒₒᵣ}
variable {W A : Type*} [Tarski.Structure Host W] [ORingStructure A]
variable (reading : P.ModelReading W A)

theorem directGraph_represents (marker output : W) (number : A) :
    Represents (directPoints reading marker).symm output number ↔
      output = reading.embed number := by
  have result := DomainReads.faithful_represents
    (pr := (directPoints reading marker).symm)
    (directPoints reading marker).symm.injective output (directPoints reading marker number)
  simpa using result

namespace GraphInputSemantics
variable {ι : Interp Host} {marker : W} {project : DomainAt ι marker → A}

omit [ORingStructure A] in
theorem inputs_bShift {ξ : Type*} {n : Nat} (term : ArithmeticSemiterm ξ n)
    (bound : Fin n → W) (free : ξ → W) (numbers : Fin n → A) (parameters : ξ → A)
    (extra : W) (extraNumber : A) :
    Inputs (project := project) (extra :> bound) free (extraNumber :> numbers) parameters
        (Rew.bShift term) ↔ Inputs (project := project) bound free numbers parameters term := by
  induction term with
  | bvar i => simp [Inputs]
  | fvar i => simp [Inputs]
  | func symbol terms ih => simp [Inputs,Rew.func,ih]

end GraphInputSemantics

theorem closedGraph_eval {n : Nat} (term : ArithmeticSemiterm Empty n)
    (marker output : W) (numbers : Fin n → A) :
    (closedGraph (ofDirect P) term).Evalb
        (output :> marker :> (reading.embed ∘ numbers)) ↔
      output = reading.embed (term.val numbers Empty.elim) := by
  have inputs : GraphInputSemantics.Inputs (project := (directPoints reading marker).symm)
      (reading.embed ∘ numbers) Empty.elim numbers Empty.elim term := by
    induction term with
    | bvar i => exact (directGraph_represents reading marker _ _).mpr rfl
    | fvar i => exact i.elim
    | func _ terms ih => exact ih
  have shifted := (GraphInputSemantics.inputs_bShift (project := (directPoints reading marker).symm)
    term (reading.embed ∘ numbers) Empty.elim numbers Empty.elim marker 0).mpr inputs
  have result := GraphInputSemantics.eval_graph (domainReads_of_direct reading marker)
    (#0 : ClosedSemiterm Host (n+1)) (Rew.bShift term)
    (marker :> (reading.embed ∘ numbers)) Empty.elim (0 :> numbers) Empty.elim
    shifted rfl output
  simpa [closedGraph,directGraph_represents reading] using result

end OpenTuring.Arithmetic.Interpretation
