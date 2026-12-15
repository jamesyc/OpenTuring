module
public import OpenTuring.Theory.NF.FiniteAxioms.Evaluation.EvaluatedCanonicalDomains
public import OpenTuring.Theory.NF.FiniteAxioms.Evaluation.CantorianFlagTransport
public import OpenTuring.Theory.NF.FiniteAxioms.Evaluation.SupportedPlacementWindows

/-! Actual common bounded truth propagates a represented injection
bound to every canonical index at the end of an internally finite
interval. All adjacent selector windows are constructed from placement. -/
@[expose] public section
namespace OpenTuring.Theory.NF.FiniteAxioms.Evaluation.SupportedWindow
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.Supported
open OpenTuring.SetTheory.Supported.Tower OpenTuring.SetTheory.Recursion
open OpenTuring.OmegaInterpretation (arithmeticTranslation)
open OpenTuring.Encoding.Pairing.Square
open scoped FFL.FirstOrder.Arithmetic

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {order : DefinableGlobalWellOrder V} (ladder : ClosedLadder order) (top : Ordinal V)
local notation "N" => arithmeticTranslation.Model V
attribute [local irreducible] arithmeticTranslation

theorem domain_bound_of_common_truth {length cutoff lower upper base start last : N}
    {sample placement bound : V} {truth : N → Prop}
    (enumeration : OrdinalSample.Enumerates length.val sample placement)
    (bounded : ∀ stage ∈ sample, stage ∈ succ (top : V)) (proper : ∀ stage ∈ sample, stage ≠ 0)
    (reference : Window top placement base)
    (common : WindowTruth (SupportedAlgebra.algebra ladder top) (SupportedAlgebra.membership ladder top)
      placement cutoff lower upper truth)
    (after : lower ≤ position base 4) (before : position base 4 ≤ upper)
    (space : 5 ≤ start) (padding : start+last+8 < length)
    (truthStart : lower ≤ start+4) (truthEnd : start+last+4 ≤ upper)
    (graph object : N)
    (flagBounds : ∀ tag : Fin 3, Tags.evenCode graph
      (Numerical.binaryValue (OperationTag.flag tag) graph (frameCode object)) < cutoff)
    (flags : ∀ tag, CantorianSelectors.Context.condition ladder top tag (flagContext ladder top placement base graph object))
    (injection : membersAt ladder top placement start object 0 ≤# bound) :
    CanonicalEnumeration.domain order (membersAt ladder top placement (start+last) object 0) ⊆
      order.subsetPredecessorBound bound := by
  have windows (index : N) (inside : index < last) : Window top placement (start+index) :=
    window_of_enumeration enumeration (space.trans (by simp))
      ((NaturalWindows.add_on_right (NaturalWindows.add_on_left inside.le start) 8).trans_lt padding)
      bounded proper
  apply evaluated_domain_bounded ladder top graph object start last windows _ injection
  intro index inside
  have lowerBound : lower ≤ position (start+index) 4 := by
    simp only [position,Nat.cast_ofNat]
    exact truthStart.trans (NaturalWindows.add_on_right (by simp : start ≤ start+index) 4)
  have upperBound : position (start+index) 4 ≤ upper := by
    simp only [position,Nat.cast_ofNat]
    exact (NaturalWindows.add_on_right (NaturalWindows.add_on_left inside.le start) 4).trans truthEnd
  exact reference.transfer_flags (windows index inside) common graph object flagBounds after before lowerBound upperBound flags

end OpenTuring.Theory.NF.FiniteAxioms.Evaluation.SupportedWindow
