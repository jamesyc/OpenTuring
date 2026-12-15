module
public import OpenTuring.Theory.NF.FiniteAxioms.Evaluation.CantorianMixedNumericClauses
import Mathlib.Tactic.FinCases

/-! The mixed clauses in the actual bounded checker. Every use of a
geometric support is restricted to the internal code bounds extracted from
that clause's displayed support list. -/
@[expose] public section
namespace OpenTuring.Theory.NF.FiniteAxioms.Evaluation.SupportedWindow
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Supported
open OpenTuring.SetTheory.Supported.Tower
open OpenTuring.OmegaInterpretation (arithmeticTranslation lt_iff_mem)
open OpenTuring.Encoding.Pairing.Square
open ClauseBounds
open scoped FFL.FirstOrder.Arithmetic

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {order : DefinableGlobalWellOrder V} {ladder : ClosedLadder order} {top : Ordinal V}
local notation "N" => arithmeticTranslation.Model V
attribute [local irreducible] arithmeticTranslation Numerical.binaryValue
variable {placement : V} {base : arithmeticTranslation.Model V}

theorem support_for_clause {cutoff : N}
    (supported : BoundedFlagsHaveSupport ladder top placement base cutoff)
    {clause : Clause} {numbers : Fin 4 → N} (bounded : Below clause numbers cutoff)
    (flagsIncluded : ∀ index : Fin 3, Numerical.atomTerm .member
      ![Syntax.x,Syntax.f (OperationTag.flag index) Syntax.x (Syntax.frame Syntax.y)] ∈ Numerical.support clause)
    (memberTerm : Syntax.Term)
    (memberIncluded : Numerical.atomTerm .member ![memberTerm,Syntax.y] ∈ Numerical.support clause)
    (flags : ∀ index, CantorianSelectors.Context.condition ladder top index
      (flagContext ladder top placement base (numbers 0) (numbers 1))) :
    MixedSupport ladder top placement base (numbers 1) := by
  have flagsBound := flag_bounds bounded flagsIncluded
  have membershipBound := member_bound bounded memberTerm Syntax.y memberIncluded
  exact supported (numbers 0) (numbers 1)
    (lt_of_le_of_lt (Tags.evenCode_coordinates _ _).1 (flagsBound 0))
    (lt_of_le_of_lt (Tags.evenCode_coordinates _ _).2 membershipBound) flagsBound flags

theorem Window.mixed_satisfied (window : Window top placement base)
    {cutoff : N} {truthSet : V}
    (common : WindowTruth (SupportedAlgebra.algebra ladder top) (SupportedAlgebra.membership ladder top)
      placement cutoff base (position base 5) (FiniteSatisfaction.truthPredicate truthSet))
    (supported : BoundedFlagsHaveSupport ladder top placement base cutoff)
    (indices : NamedIndicesAgree ladder top placement base cutoff)
    (clause : CantorianClause) (mixed : clause = .c1 ∨ clause = .c2 ∨ clause = .c3) :
    FiniteSatisfaction.ClauseSatisfied (.inr clause) truthSet cutoff.val := by
  intro numbers guarded
  have bounded : Below (.inr clause) numbers cutoff :=
    fun atom included => (lt_iff_mem _ _).mpr (guarded atom included)
  apply (cantorianBody_eval (Numerical.signature (FiniteSatisfaction.truthPredicate truthSet)) clause numbers).mpr
  rcases mixed with rfl | rfl | rfl
  · apply window.c1_meaning common numbers bounded
    · intro flags
      exact support_for_clause supported bounded (by
        intro i; fin_cases i <;>
          simp [Numerical.support,Syntax.body,Syntax.cantorianBody,Syntax.flags,Syntax.flag,Syntax.memAtom,Syntax.extraGuards,Semiformula.neg,Numerical.atoms])
        Syntax.p (by
          simp [Numerical.support,Syntax.body,Syntax.cantorianBody,Syntax.flags,Syntax.flag,Syntax.memAtom,Syntax.extraGuards,Semiformula.neg,Numerical.atoms]) flags
    · exact indices
  · apply window.c2_meaning common numbers bounded
    intro flags
    exact support_for_clause supported bounded (by
      intro i; fin_cases i <;>
        simp [Numerical.support,Syntax.body,Syntax.cantorianBody,Syntax.flags,Syntax.flag,Syntax.memAtom,Syntax.extraGuards,Semiformula.neg,Numerical.atoms])
      (Syntax.first Syntax.p) (by
        simp [Numerical.support,Syntax.body,Syntax.cantorianBody,Syntax.flags,Syntax.flag,Syntax.memAtom,Syntax.extraGuards,Semiformula.neg,Numerical.atoms]) flags
  · apply window.c3_meaning common numbers bounded
    · intro flags
      exact support_for_clause supported bounded (by
        intro i; fin_cases i <;>
          simp [Numerical.support,Syntax.body,Syntax.cantorianBody,Syntax.flags,Syntax.flag,Syntax.memAtom,Syntax.eqAtom,Syntax.extraGuards,Semiformula.neg,Numerical.atoms])
        (Syntax.first Syntax.p) (by
          simp [Numerical.support,Syntax.body,Syntax.cantorianBody,Syntax.flags,Syntax.flag,Syntax.memAtom,Syntax.eqAtom,Syntax.extraGuards,Semiformula.neg,Numerical.atoms]) flags
    · exact indices

end OpenTuring.Theory.NF.FiniteAxioms.Evaluation.SupportedWindow
