module
public import OpenTuring.Theory.NF.FiniteAxioms.Evaluation.CantorianWitnessEvaluation

/-! The twelve numerical relation-failure clauses. The source and target
witnesses and four coherent components are the concrete bounded selectors,
read through the actual finite evaluator at their prescribed positions. -/
@[expose] public section
namespace OpenTuring.Theory.NF.FiniteAxioms.Evaluation.SupportedWindow
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Supported
open OpenTuring.SetTheory.Supported.Tower OpenTuring.SetTheory.Supported.Tower.TypedRelations
open OpenTuring.OmegaInterpretation (arithmeticTranslation)
open OpenTuring.Encoding.Pairing.Square
open ClauseBounds
open scoped FFL.FirstOrder.Arithmetic

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {order : DefinableGlobalWellOrder V} {ladder : ClosedLadder order} {top : Ordinal V}
local notation "N" => arithmeticTranslation.Model V
attribute [local irreducible] arithmeticTranslation Numerical.binaryValue
variable {placement : V} {base : arithmeticTranslation.Model V}

theorem Window.k1a_meaning (window : Window top placement base)
    {cutoff : N} {truth : N → Prop}
    (common : WindowTruth (SupportedAlgebra.algebra ladder top) (SupportedAlgebra.membership ladder top)
      placement cutoff base (position base 5) truth)
    (numbers : Fin 4 → N) (bounded : Below (.inr .k1a) numbers cutoff) :
    cantorianMeaning (Numerical.signature truth) numbers .k1a := by
  have outputBound := member_bound bounded (Syntax.witness 26 Syntax.x Syntax.y) Syntax.y (by simp [Numerical.support,Syntax.body,Syntax.cantorianBody,Syntax.flag,Syntax.memAtom,Syntax.extraGuards,Semiformula.neg,Numerical.atoms])
  have reading := window.witness_source_member (ladder := ladder) common numbers 0
    (by change Tags.evenCode (code numbers (Syntax.witness 26 Syntax.x Syntax.y)) (numbers 1) < cutoff
        simpa only [code_y] using outputBound)
  change (¬(Numerical.signature truth).flag 0 (numbers 0) (numbers 1)) →
    truth (Tags.evenCode (code numbers (Syntax.witness 26 Syntax.x Syntax.y)) (numbers 1))
  intro denied
  have actualDenied := window.literal_flag_denied common numbers bounded 0 (by simp [Numerical.support,Syntax.body,Syntax.cantorianBody,Syntax.flag,Syntax.memAtom,Syntax.extraGuards,Semiformula.neg,Numerical.atoms]) denied
  exact reading.mpr (CantorianWitnessClauses.source_missing ladder top
    (window.failure_slice (numbers 0) (numbers 1)) actualDenied).1

theorem Window.k2a_meaning (window : Window top placement base)
    {cutoff : N} {truth : N → Prop}
    (common : WindowTruth (SupportedAlgebra.algebra ladder top) (SupportedAlgebra.membership ladder top)
      placement cutoff base (position base 5) truth)
    (numbers : Fin 4 → N) (bounded : Below (.inr .k2a) numbers cutoff) :
    cantorianMeaning (Numerical.signature truth) numbers .k2a := by
  have outputBound := member_bound bounded (Syntax.witness 27 Syntax.x Syntax.y) (Syntax.image Syntax.y) (by simp [Numerical.support,Syntax.body,Syntax.cantorianBody,Syntax.flag,Syntax.memAtom,Syntax.extraGuards,Semiformula.neg,Numerical.atoms])
  have reading := window.witness_target_member (ladder := ladder) common numbers 1
    (by change Tags.evenCode (code numbers (Syntax.witness 27 Syntax.x Syntax.y)) (imageCode (numbers 1)) < cutoff
        simpa only [code_image,code_y] using outputBound)
  change (¬(Numerical.signature truth).flag 1 (numbers 0) (numbers 1)) →
    truth (Tags.evenCode (code numbers (Syntax.witness 27 Syntax.x Syntax.y)) (imageCode (numbers 1)))
  intro denied
  have actualDenied := window.literal_flag_denied common numbers bounded 1 (by simp [Numerical.support,Syntax.body,Syntax.cantorianBody,Syntax.flag,Syntax.memAtom,Syntax.extraGuards,Semiformula.neg,Numerical.atoms]) denied
  exact reading.mpr (CantorianWitnessClauses.target_missing ladder top
    (window.failure_slice (numbers 0) (numbers 1)) actualDenied).1

theorem Window.k3a_meaning (window : Window top placement base)
    {cutoff : N} {truth : N → Prop}
    (common : WindowTruth (SupportedAlgebra.algebra ladder top) (SupportedAlgebra.membership ladder top)
      placement cutoff base (position base 5) truth)
    (numbers : Fin 4 → N) (bounded : Below (.inr .k3a) numbers cutoff) :
    cantorianMeaning (Numerical.signature truth) numbers .k3a := by
  have outputBound := member_bound bounded (Syntax.witness 28 Syntax.x Syntax.y) Syntax.y (by simp [Numerical.support,Syntax.body,Syntax.cantorianBody,Syntax.flag,Syntax.memAtom,Syntax.extraGuards,Semiformula.neg,Numerical.atoms])
  have reading := window.witness_source_member (ladder := ladder) common numbers 2
    (by change Tags.evenCode (code numbers (Syntax.witness 28 Syntax.x Syntax.y)) (numbers 1) < cutoff
        simpa only [code_y] using outputBound)
  change (¬(Numerical.signature truth).flag 2 (numbers 0) (numbers 1)) →
    truth (Tags.evenCode (code numbers (Syntax.witness 28 Syntax.x Syntax.y)) (numbers 1))
  intro denied
  have actualDenied := window.literal_flag_denied common numbers bounded 2 (by simp [Numerical.support,Syntax.body,Syntax.cantorianBody,Syntax.flag,Syntax.memAtom,Syntax.extraGuards,Semiformula.neg,Numerical.atoms]) denied
  exact reading.mpr (CantorianWitnessClauses.coherent_failure ladder top
    (window.failure_slice (numbers 0) (numbers 1)) actualDenied).1

theorem Window.k3c_meaning (window : Window top placement base)
    {cutoff : N} {truth : N → Prop}
    (common : WindowTruth (SupportedAlgebra.algebra ladder top) (SupportedAlgebra.membership ladder top)
      placement cutoff base (position base 5) truth)
    (numbers : Fin 4 → N) (bounded : Below (.inr .k3c) numbers cutoff) :
    cantorianMeaning (Numerical.signature truth) numbers .k3c := by
  have outputBound := member_bound bounded (Syntax.witness 30 Syntax.x Syntax.y) Syntax.y (by simp [Numerical.support,Syntax.body,Syntax.cantorianBody,Syntax.flag,Syntax.memAtom,Syntax.extraGuards,Semiformula.neg,Numerical.atoms])
  have reading := window.witness_source_member (ladder := ladder) common numbers 4
    (by change Tags.evenCode (code numbers (Syntax.witness 30 Syntax.x Syntax.y)) (numbers 1) < cutoff
        simpa only [code_y] using outputBound)
  change (¬(Numerical.signature truth).flag 2 (numbers 0) (numbers 1)) →
    truth (Tags.evenCode (code numbers (Syntax.witness 30 Syntax.x Syntax.y)) (numbers 1))
  intro denied
  have actualDenied := window.literal_flag_denied common numbers bounded 2 (by simp [Numerical.support,Syntax.body,Syntax.cantorianBody,Syntax.flag,Syntax.memAtom,Syntax.extraGuards,Semiformula.neg,Numerical.atoms]) denied
  exact reading.mpr (CantorianWitnessClauses.coherent_failure ladder top
    (window.failure_slice (numbers 0) (numbers 1)) actualDenied).2.2.1

theorem Window.k3s_meaning (window : Window top placement base)
    {cutoff : N} {truth : N → Prop}
    (common : WindowTruth (SupportedAlgebra.algebra ladder top) (SupportedAlgebra.membership ladder top)
      placement cutoff base (position base 5) truth)
    (numbers : Fin 4 → N) (bounded : Below (.inr .k3s) numbers cutoff) :
    cantorianMeaning (Numerical.signature truth) numbers .k3s := by
  have outputBound := member_bound bounded (Syntax.witness 29 Syntax.x Syntax.y) (Syntax.image Syntax.y) (by simp [Numerical.support,Syntax.body,Syntax.cantorianBody,Syntax.flag,Syntax.memAtom,Syntax.extraGuards,Semiformula.neg,Numerical.atoms])
  have reading := window.witness_target_member (ladder := ladder) common numbers 3
    (by change Tags.evenCode (code numbers (Syntax.witness 29 Syntax.x Syntax.y)) (imageCode (numbers 1)) < cutoff
        simpa only [code_image,code_y] using outputBound)
  change (¬(Numerical.signature truth).flag 2 (numbers 0) (numbers 1)) →
    truth (Tags.evenCode (code numbers (Syntax.witness 29 Syntax.x Syntax.y)) (imageCode (numbers 1)))
  intro denied
  have actualDenied := window.literal_flag_denied common numbers bounded 2 (by simp [Numerical.support,Syntax.body,Syntax.cantorianBody,Syntax.flag,Syntax.memAtom,Syntax.extraGuards,Semiformula.neg,Numerical.atoms]) denied
  exact reading.mpr (CantorianWitnessClauses.coherent_failure ladder top
    (window.failure_slice (numbers 0) (numbers 1)) actualDenied).2.1

theorem Window.k3t_meaning (window : Window top placement base)
    {cutoff : N} {truth : N → Prop}
    (common : WindowTruth (SupportedAlgebra.algebra ladder top) (SupportedAlgebra.membership ladder top)
      placement cutoff base (position base 5) truth)
    (numbers : Fin 4 → N) (bounded : Below (.inr .k3t) numbers cutoff) :
    cantorianMeaning (Numerical.signature truth) numbers .k3t := by
  have outputBound := member_bound bounded (Syntax.witness 31 Syntax.x Syntax.y) (Syntax.image Syntax.y) (by simp [Numerical.support,Syntax.body,Syntax.cantorianBody,Syntax.flag,Syntax.memAtom,Syntax.extraGuards,Semiformula.neg,Numerical.atoms])
  have reading := window.witness_target_member (ladder := ladder) common numbers 5
    (by change Tags.evenCode (code numbers (Syntax.witness 31 Syntax.x Syntax.y)) (imageCode (numbers 1)) < cutoff
        simpa only [code_image,code_y] using outputBound)
  change (¬(Numerical.signature truth).flag 2 (numbers 0) (numbers 1)) →
    truth (Tags.evenCode (code numbers (Syntax.witness 31 Syntax.x Syntax.y)) (imageCode (numbers 1)))
  intro denied
  have actualDenied := window.literal_flag_denied common numbers bounded 2 (by simp [Numerical.support,Syntax.body,Syntax.cantorianBody,Syntax.flag,Syntax.memAtom,Syntax.extraGuards,Semiformula.neg,Numerical.atoms]) denied
  exact reading.mpr (CantorianWitnessClauses.coherent_failure ladder top
    (window.failure_slice (numbers 0) (numbers 1)) actualDenied).2.2.2.1

theorem Window.k3p_meaning (window : Window top placement base)
    {cutoff : N} {truth : N → Prop}
    (common : WindowTruth (SupportedAlgebra.algebra ladder top) (SupportedAlgebra.membership ladder top)
      placement cutoff base (position base 5) truth)
    (numbers : Fin 4 → N) (bounded : Below (.inr .k3p) numbers cutoff) :
    cantorianMeaning (Numerical.signature truth) numbers .k3p := by
  have outputBound := member_bound bounded (Syntax.pair (Syntax.witness 28 Syntax.x Syntax.y) (Syntax.witness 29 Syntax.x Syntax.y)) Syntax.x (by simp [Numerical.support,Syntax.body,Syntax.cantorianBody,Syntax.flag,Syntax.memAtom,Syntax.extraGuards,Semiformula.neg,Numerical.atoms])
  have reading := window.witness_edge (ladder := ladder) common numbers 2 3
    (by change Tags.evenCode (code numbers (Syntax.pair (Syntax.witness 28 Syntax.x Syntax.y) (Syntax.witness 29 Syntax.x Syntax.y))) (numbers 0) < cutoff
        simpa only [code_x] using outputBound)
  change (¬(Numerical.signature truth).flag 2 (numbers 0) (numbers 1)) →
    truth (Tags.evenCode (code numbers (Syntax.pair (Syntax.witness 28 Syntax.x Syntax.y) (Syntax.witness 29 Syntax.x Syntax.y))) (numbers 0))
  intro denied
  have actualDenied := window.literal_flag_denied common numbers bounded 2 (by simp [Numerical.support,Syntax.body,Syntax.cantorianBody,Syntax.flag,Syntax.memAtom,Syntax.extraGuards,Semiformula.neg,Numerical.atoms]) denied
  exact reading.mpr (CantorianWitnessClauses.coherent_failure ladder top
    (window.failure_slice (numbers 0) (numbers 1)) actualDenied).2.2.2.2.1

theorem Window.k3q_meaning (window : Window top placement base)
    {cutoff : N} {truth : N → Prop}
    (common : WindowTruth (SupportedAlgebra.algebra ladder top) (SupportedAlgebra.membership ladder top)
      placement cutoff base (position base 5) truth)
    (numbers : Fin 4 → N) (bounded : Below (.inr .k3q) numbers cutoff) :
    cantorianMeaning (Numerical.signature truth) numbers .k3q := by
  have outputBound := member_bound bounded (Syntax.pair (Syntax.witness 30 Syntax.x Syntax.y) (Syntax.witness 31 Syntax.x Syntax.y)) Syntax.x (by simp [Numerical.support,Syntax.body,Syntax.cantorianBody,Syntax.flag,Syntax.memAtom,Syntax.extraGuards,Semiformula.neg,Numerical.atoms])
  have reading := window.witness_edge (ladder := ladder) common numbers 4 5
    (by change Tags.evenCode (code numbers (Syntax.pair (Syntax.witness 30 Syntax.x Syntax.y) (Syntax.witness 31 Syntax.x Syntax.y))) (numbers 0) < cutoff
        simpa only [code_x] using outputBound)
  change (¬(Numerical.signature truth).flag 2 (numbers 0) (numbers 1)) →
    truth (Tags.evenCode (code numbers (Syntax.pair (Syntax.witness 30 Syntax.x Syntax.y) (Syntax.witness 31 Syntax.x Syntax.y))) (numbers 0))
  intro denied
  have actualDenied := window.literal_flag_denied common numbers bounded 2 (by simp [Numerical.support,Syntax.body,Syntax.cantorianBody,Syntax.flag,Syntax.memAtom,Syntax.extraGuards,Semiformula.neg,Numerical.atoms]) denied
  exact reading.mpr (CantorianWitnessClauses.coherent_failure ladder top
    (window.failure_slice (numbers 0) (numbers 1)) actualDenied).2.2.2.2.2.1

theorem Window.k3o_meaning (window : Window top placement base)
    {cutoff : N} {truth : N → Prop}
    (common : WindowTruth (SupportedAlgebra.algebra ladder top) (SupportedAlgebra.membership ladder top)
      placement cutoff base (position base 5) truth)
    (numbers : Fin 4 → N) (bounded : Below (.inr .k3o) numbers cutoff) :
    cantorianMeaning (Numerical.signature truth) numbers .k3o := by
  have inputBound := equal_bound bounded (Syntax.witness 28 Syntax.x Syntax.y) (Syntax.witness 30 Syntax.x Syntax.y) (by simp [Numerical.support,Syntax.body,Syntax.cantorianBody,Syntax.flag,Syntax.memAtom,Syntax.eqAtom,Syntax.extraGuards,Semiformula.neg,Numerical.atoms])
  have outputBound := equal_bound bounded (Syntax.witness 29 Syntax.x Syntax.y) (Syntax.witness 31 Syntax.x Syntax.y) (by simp [Numerical.support,Syntax.body,Syntax.cantorianBody,Syntax.flag,Syntax.memAtom,Syntax.eqAtom,Syntax.extraGuards,Semiformula.neg,Numerical.atoms])
  have inputReading := window.witness_equal (ladder := ladder) common numbers 2 4 inputBound
  have outputReading := window.witness_equal (ladder := ladder) common numbers 3 5 outputBound
  change (¬(Numerical.signature truth).flag 2 (numbers 0) (numbers 1)) ∧
    ¬truth (Tags.oddCode (code numbers (Syntax.witness 28 Syntax.x Syntax.y)) (code numbers (Syntax.witness 30 Syntax.x Syntax.y))) →
    truth (Tags.oddCode (code numbers (Syntax.witness 29 Syntax.x Syntax.y)) (code numbers (Syntax.witness 31 Syntax.x Syntax.y)))
  rintro ⟨denied,comparison⟩
  have actualDenied := window.literal_flag_denied common numbers bounded 2 (by simp [Numerical.support,Syntax.body,Syntax.cantorianBody,Syntax.flag,Syntax.memAtom,Syntax.eqAtom,Syntax.extraGuards,Semiformula.neg,Numerical.atoms]) denied
  exact outputReading.mpr (CantorianWitnessClauses.failure_equal_targets ladder top
    (window.failure_slice (numbers 0) (numbers 1)) actualDenied ((not_congr inputReading).mp comparison))

theorem Window.k3n_meaning (window : Window top placement base)
    {cutoff : N} {truth : N → Prop}
    (common : WindowTruth (SupportedAlgebra.algebra ladder top) (SupportedAlgebra.membership ladder top)
      placement cutoff base (position base 5) truth)
    (numbers : Fin 4 → N) (bounded : Below (.inr .k3n) numbers cutoff) :
    cantorianMeaning (Numerical.signature truth) numbers .k3n := by
  have inputBound := equal_bound bounded (Syntax.witness 28 Syntax.x Syntax.y) (Syntax.witness 30 Syntax.x Syntax.y) (by simp [Numerical.support,Syntax.body,Syntax.cantorianBody,Syntax.flag,Syntax.memAtom,Syntax.eqAtom,Syntax.extraGuards,Semiformula.neg,Numerical.atoms])
  have outputBound := equal_bound bounded (Syntax.witness 29 Syntax.x Syntax.y) (Syntax.witness 31 Syntax.x Syntax.y) (by simp [Numerical.support,Syntax.body,Syntax.cantorianBody,Syntax.flag,Syntax.memAtom,Syntax.eqAtom,Syntax.extraGuards,Semiformula.neg,Numerical.atoms])
  have inputReading := window.witness_equal (ladder := ladder) common numbers 2 4 inputBound
  have outputReading := window.witness_equal (ladder := ladder) common numbers 3 5 outputBound
  change (¬(Numerical.signature truth).flag 2 (numbers 0) (numbers 1)) ∧
    truth (Tags.oddCode (code numbers (Syntax.witness 28 Syntax.x Syntax.y)) (code numbers (Syntax.witness 30 Syntax.x Syntax.y))) →
    ¬truth (Tags.oddCode (code numbers (Syntax.witness 29 Syntax.x Syntax.y)) (code numbers (Syntax.witness 31 Syntax.x Syntax.y)))
  rintro ⟨denied,comparison⟩
  have actualDenied := window.literal_flag_denied common numbers bounded 2 (by simp [Numerical.support,Syntax.body,Syntax.cantorianBody,Syntax.flag,Syntax.memAtom,Syntax.eqAtom,Syntax.extraGuards,Semiformula.neg,Numerical.atoms]) denied
  exact (not_congr outputReading).mpr (CantorianWitnessClauses.failure_different_targets ladder top
    (window.failure_slice (numbers 0) (numbers 1)) actualDenied (inputReading.mp comparison))

theorem Window.k1b_meaning (window : Window top placement base)
    {cutoff : N} {truth : N → Prop}
    (common : WindowTruth (SupportedAlgebra.algebra ladder top) (SupportedAlgebra.membership ladder top)
      placement cutoff base (position base 5) truth)
    (numbers : Fin 4 → N) (bounded : Below (.inr .k1b) numbers cutoff) :
    cantorianMeaning (Numerical.signature truth) numbers .k1b := by
  have inputReading := window.member_at common (code numbers Syntax.p) (code numbers Syntax.y)
    (member_bound bounded Syntax.p Syntax.y (by simp [Numerical.support,Syntax.body,Syntax.cantorianBody,Syntax.flag,Syntax.memAtom,Syntax.extraGuards,Semiformula.neg,Numerical.atoms])) 0
  have outputReading := window.member_at common (code numbers (Syntax.pair (Syntax.witness 26 Syntax.x Syntax.y) (Syntax.single Syntax.p))) (code numbers Syntax.x)
    (member_bound bounded (Syntax.pair (Syntax.witness 26 Syntax.x Syntax.y) (Syntax.single Syntax.p)) Syntax.x (by simp [Numerical.support,Syntax.body,Syntax.cantorianBody,Syntax.flag,Syntax.memAtom,Syntax.extraGuards,Semiformula.neg,Numerical.atoms])) 3
  change (¬(Numerical.signature truth).flag 0 (numbers 0) (numbers 1)) ∧
    truth (Tags.evenCode (code numbers Syntax.p) (code numbers Syntax.y)) →
    ¬truth (Tags.evenCode (code numbers (Syntax.pair (Syntax.witness 26 Syntax.x Syntax.y) (Syntax.single Syntax.p))) (code numbers Syntax.x))
  rintro ⟨denied,member⟩
  have actualDenied := window.literal_flag_denied common numbers bounded 0 (by simp [Numerical.support,Syntax.body,Syntax.cantorianBody,Syntax.flag,Syntax.memAtom,Syntax.extraGuards,Semiformula.neg,Numerical.atoms]) denied
  have actual := CantorianWitnessClauses.source_missing ladder top (window.failure_slice (numbers 0) (numbers 1)) actualDenied
  have targetMember : singletonObject (level placement base 0) (evalAt ladder top placement base (code numbers Syntax.p) 0) ∈
      CantorianSelectors.Context.failureTarget ladder top (failureContext ladder top placement base (numbers 0) (numbers 1)) := by
    apply (window.target_image (numbers 0) (numbers 1) _).mpr
    exact ⟨evalAt ladder top placement base (code numbers Syntax.p) 0,inputReading.mp member,rfl⟩
  have pairReading : evalAt ladder top placement base (code numbers (Syntax.pair (Syntax.witness 26 Syntax.x Syntax.y) (Syntax.single Syntax.p))) 3 =
      orderedObject ladder top (level placement base 1) (level placement base 2) (level placement base 3)
        (evalAt ladder top placement base (code numbers (Syntax.witness 26 Syntax.x Syntax.y)) 1)
        (evalAt ladder top placement base (code numbers (Syntax.single Syntax.p)) 1) := window.eval_pair_code numbers _ _ 1
  have singleReading : evalAt ladder top placement base (code numbers (Syntax.single Syntax.p)) 1 =
      singletonObject (level placement base 0) (evalAt ladder top placement base (code numbers Syntax.p) 0) := window.eval_single_code numbers Syntax.p 0
  have witnessReading : evalAt ladder top placement base (code numbers (Syntax.witness 26 Syntax.x Syntax.y)) 1 =
      CantorianSelectors.guarded ladder top 4 (failureContext ladder top placement base (numbers 0) (numbers 1)) :=
    window.eval_witness_code numbers 0
  apply (not_congr outputReading).mpr
  intro output
  apply actual.2 _ targetMember
  apply (window.failure_relation (numbers 0) (numbers 1) _ _).mpr
  change evalAt ladder top placement base (code numbers (Syntax.pair (Syntax.witness 26 Syntax.x Syntax.y) (Syntax.single Syntax.p))) 3 ∈
    objectExtension (pool ladder top) (books ladder top) (decoders ladder top)
      (evalAt ladder top placement base (numbers 0) 4) (level placement base 3) at output
  rw [pairReading,singleReading,witnessReading] at output
  exact output

theorem Window.k2b_meaning (window : Window top placement base)
    {cutoff : N} {truth : N → Prop}
    (common : WindowTruth (SupportedAlgebra.algebra ladder top) (SupportedAlgebra.membership ladder top)
      placement cutoff base (position base 5) truth)
    (numbers : Fin 4 → N) (bounded : Below (.inr .k2b) numbers cutoff) :
    cantorianMeaning (Numerical.signature truth) numbers .k2b := by
  have inputReading := window.member_at common (code numbers Syntax.p) (code numbers Syntax.y)
    (member_bound bounded Syntax.p Syntax.y (by simp [Numerical.support,Syntax.body,Syntax.cantorianBody,Syntax.flag,Syntax.memAtom,Syntax.extraGuards,Semiformula.neg,Numerical.atoms])) 1
  have outputReading := window.member_at common (code numbers (Syntax.pair Syntax.p (Syntax.witness 27 Syntax.x Syntax.y))) (code numbers Syntax.x)
    (member_bound bounded (Syntax.pair Syntax.p (Syntax.witness 27 Syntax.x Syntax.y)) Syntax.x (by simp [Numerical.support,Syntax.body,Syntax.cantorianBody,Syntax.flag,Syntax.memAtom,Syntax.extraGuards,Semiformula.neg,Numerical.atoms])) 3
  change (¬(Numerical.signature truth).flag 1 (numbers 0) (numbers 1)) ∧
    truth (Tags.evenCode (code numbers Syntax.p) (code numbers Syntax.y)) →
    ¬truth (Tags.evenCode (code numbers (Syntax.pair Syntax.p (Syntax.witness 27 Syntax.x Syntax.y))) (code numbers Syntax.x))
  rintro ⟨denied,member⟩
  have actualDenied := window.literal_flag_denied common numbers bounded 1 (by simp [Numerical.support,Syntax.body,Syntax.cantorianBody,Syntax.flag,Syntax.memAtom,Syntax.extraGuards,Semiformula.neg,Numerical.atoms]) denied
  have actual := CantorianWitnessClauses.target_missing ladder top (window.failure_slice (numbers 0) (numbers 1)) actualDenied
  have sourceMember : evalAt ladder top placement base (code numbers Syntax.p) 1 ∈
      CantorianSelectors.Context.failureSource ladder top (failureContext ladder top placement base (numbers 0) (numbers 1)) := by
    rw [window.failure_source]
    exact inputReading.mp member
  have pairReading : evalAt ladder top placement base (code numbers (Syntax.pair Syntax.p (Syntax.witness 27 Syntax.x Syntax.y))) 3 =
      orderedObject ladder top (level placement base 1) (level placement base 2) (level placement base 3)
        (evalAt ladder top placement base (code numbers Syntax.p) 1)
        (evalAt ladder top placement base (code numbers (Syntax.witness 27 Syntax.x Syntax.y)) 1) := window.eval_pair_code numbers _ _ 1
  have witnessReading : evalAt ladder top placement base (code numbers (Syntax.witness 27 Syntax.x Syntax.y)) 1 =
      CantorianSelectors.guarded ladder top 5 (failureContext ladder top placement base (numbers 0) (numbers 1)) :=
    window.eval_witness_code numbers 1
  apply (not_congr outputReading).mpr
  intro output
  apply actual.2 _ sourceMember
  apply (window.failure_relation (numbers 0) (numbers 1) _ _).mpr
  change evalAt ladder top placement base (code numbers (Syntax.pair Syntax.p (Syntax.witness 27 Syntax.x Syntax.y))) 3 ∈
    objectExtension (pool ladder top) (books ladder top) (decoders ladder top)
      (evalAt ladder top placement base (numbers 0) 4) (level placement base 3) at output
  rw [pairReading,witnessReading] at output
  exact output

end OpenTuring.Theory.NF.FiniteAxioms.Evaluation.SupportedWindow
