module
public import OpenTuring.Theory.NF.FiniteAxioms.Evaluation.CantorianImageNumericClauses
public import OpenTuring.Theory.NF.FiniteAxioms.Evaluation.CantorianWitnessNumericClauses
public import OpenTuring.Theory.NF.FiniteAxioms.FiniteSatisfaction.Semantics

/-! Bounded satisfaction of the fifteen local optional clauses. The
three mixed-graph clauses are assembled separately with their required
support and index-agreement construction. -/
@[expose] public section
namespace OpenTuring.Theory.NF.FiniteAxioms.Evaluation.SupportedWindow
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Supported
open OpenTuring.OmegaInterpretation (arithmeticTranslation lt_iff_mem)
open ClauseBounds
open scoped FFL.FirstOrder.Arithmetic

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {order : DefinableGlobalWellOrder V} {ladder : ClosedLadder order} {top : Ordinal V}
local notation "N" => arithmeticTranslation.Model V
attribute [local irreducible] arithmeticTranslation
variable {placement : V} {base : arithmeticTranslation.Model V}

theorem Window.local_cantorian_meaning (window : Window top placement base)
    {cutoff : N} {truth : N → Prop}
    (common : WindowTruth (SupportedAlgebra.algebra ladder top) (SupportedAlgebra.membership ladder top)
      placement cutoff base (position base 5) truth)
    (clause : CantorianClause) (localClause : clause ≠ .c1 ∧ clause ≠ .c2 ∧ clause ≠ .c3)
    (numbers : Fin 4 → N) (bounded : Below (.inr clause) numbers cutoff) :
    cantorianMeaning (Numerical.signature truth) numbers clause := by
  cases clause with
  | u1a => exact window.u1a_meaning common numbers bounded
  | u1b => exact window.u1b_meaning common numbers bounded
  | u2 => exact window.u2_meaning common numbers bounded
  | k1a => exact window.k1a_meaning common numbers bounded
  | k1b => exact window.k1b_meaning common numbers bounded
  | k2a => exact window.k2a_meaning common numbers bounded
  | k2b => exact window.k2b_meaning common numbers bounded
  | k3a => exact window.k3a_meaning common numbers bounded
  | k3c => exact window.k3c_meaning common numbers bounded
  | k3s => exact window.k3s_meaning common numbers bounded
  | k3t => exact window.k3t_meaning common numbers bounded
  | k3p => exact window.k3p_meaning common numbers bounded
  | k3q => exact window.k3q_meaning common numbers bounded
  | k3o => exact window.k3o_meaning common numbers bounded
  | k3n => exact window.k3n_meaning common numbers bounded
  | c1 => exact (localClause.1 rfl).elim
  | c2 => exact (localClause.2.1 rfl).elim
  | c3 => exact (localClause.2.2 rfl).elim

theorem Window.local_cantorian_body (window : Window top placement base)
    {cutoff : N} {truth : N → Prop}
    (common : WindowTruth (SupportedAlgebra.algebra ladder top) (SupportedAlgebra.membership ladder top)
      placement cutoff base (position base 5) truth)
    (clause : CantorianClause) (localClause : clause ≠ .c1 ∧ clause ≠ .c2 ∧ clause ≠ .c3)
    (numbers : Fin 4 → N) (bounded : Below (.inr clause) numbers cutoff) :
    @Semiformula.Evalb language N 4 (structureOf (Numerical.signature truth)) numbers (Syntax.cantorianBody clause) :=
  (cantorianBody_eval (Numerical.signature truth) clause numbers).mpr
    (window.local_cantorian_meaning common clause localClause numbers bounded)

theorem Window.local_cantorian_satisfied (window : Window top placement base)
    {cutoff : N} {truthSet : V}
    (common : WindowTruth (SupportedAlgebra.algebra ladder top) (SupportedAlgebra.membership ladder top)
      placement cutoff base (position base 5) (FiniteSatisfaction.truthPredicate truthSet))
    (clause : CantorianClause) (localClause : clause ≠ .c1 ∧ clause ≠ .c2 ∧ clause ≠ .c3) :
    FiniteSatisfaction.ClauseSatisfied (.inr clause) truthSet cutoff.val := by
  intro numbers bounded
  apply window.local_cantorian_body common clause localClause numbers
  intro atom included
  exact (lt_iff_mem _ cutoff).mpr (bounded atom included)

end OpenTuring.Theory.NF.FiniteAxioms.Evaluation.SupportedWindow
