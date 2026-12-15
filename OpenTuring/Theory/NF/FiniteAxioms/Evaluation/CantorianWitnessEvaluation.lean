module
public import OpenTuring.Theory.NF.FiniteAxioms.Evaluation.CantorianNumericalFlags
public import OpenTuring.Theory.NF.FiniteAxioms.Evaluation.SyntaxWindowEvaluation

/-! Numerical readback of the six coherent failure selectors. All six
use one actual relation context, and their member, edge, and equality
atoms are read at the corresponding proper types. -/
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

theorem Window.literal_flag_denied (window : Window top placement base)
    {cutoff : N} {truth : N → Prop}
    (common : WindowTruth (SupportedAlgebra.algebra ladder top) (SupportedAlgebra.membership ladder top)
      placement cutoff base (position base 5) truth)
    {clause : Clause} (numbers : Fin 4 → N) (bounded : Below clause numbers cutoff) (index : Fin 3)
    (included : Numerical.atomTerm .member ![Syntax.x,Syntax.f (OperationTag.flag index) Syntax.x (Syntax.frame Syntax.y)] ∈
      Numerical.support clause)
    (denied : ¬(Numerical.signature truth).flag index (numbers 0) (numbers 1)) :
    ¬TypedBijections.Condition ladder top CantorianSelectors.Context.failureLevels SelectorContext.first SelectorContext.second index
      (failureContext ladder top placement base (numbers 0) (numbers 1)) := by
  have atomBound := member_bound bounded Syntax.x (Syntax.f (OperationTag.flag index) Syntax.x (Syntax.frame Syntax.y)) included
  have actualBound : Tags.evenCode (numbers 0)
      (Numerical.binaryValue (OperationTag.flag index) (numbers 0) (frameCode (numbers 1))) < cutoff := by
    simpa only [code_binary,code_frame,code_x,code_y] using atomBound
  intro condition
  apply denied
  exact (window.numeric_flag common index (numbers 0) (numbers 1) actualBound).mpr
    ((window.flag_condition index (numbers 0) (numbers 1)).mpr condition)

theorem Window.eval_witness_code (window : Window top placement base) (numbers : Fin 4 → N) (tag : Fin 6) :
    evalAt ladder top placement base (code numbers (Syntax.witness ⟨tag.val+26,by omega⟩ Syntax.x Syntax.y)) 1 =
      CantorianSelectors.guarded ladder top ⟨tag.val+4,by omega⟩
        (failureContext ladder top placement base (numbers 0) (numbers 1)) := by
  simpa only [Syntax.witness,code_binary,code_frame,code_x,code_y,failureContext] using
    window.eval_failure (ladder := ladder) tag (numbers 0) (frameCode (numbers 1))

theorem Window.witness_source_member (window : Window top placement base)
    {cutoff : N} {truth : N → Prop}
    (common : WindowTruth (SupportedAlgebra.algebra ladder top) (SupportedAlgebra.membership ladder top)
      placement cutoff base (position base 5) truth)
    (numbers : Fin 4 → N) (tag : Fin 6)
    (bounded : Tags.evenCode (code numbers (Syntax.witness ⟨tag.val+26,by omega⟩ Syntax.x Syntax.y)) (numbers 1) < cutoff) :
    truth (Tags.evenCode (code numbers (Syntax.witness ⟨tag.val+26,by omega⟩ Syntax.x Syntax.y)) (numbers 1)) ↔
      CantorianSelectors.guarded ladder top ⟨tag.val+4,by omega⟩ (failureContext ladder top placement base (numbers 0) (numbers 1)) ∈
        CantorianSelectors.Context.failureSource ladder top (failureContext ladder top placement base (numbers 0) (numbers 1)) := by
  have reading := window.member_at common (code numbers (Syntax.witness ⟨tag.val+26,by omega⟩ Syntax.x Syntax.y)) (numbers 1) bounded 1
  change truth (Tags.evenCode (code numbers (Syntax.witness ⟨tag.val+26,by omega⟩ Syntax.x Syntax.y)) (numbers 1)) ↔
    evalAt ladder top placement base (code numbers (Syntax.witness ⟨tag.val+26,by omega⟩ Syntax.x Syntax.y)) 1 ∈
      objectExtension (pool ladder top) (books ladder top) (decoders ladder top)
        (evalAt ladder top placement base (numbers 1) 2) (level placement base 1) at reading
  rw [window.eval_witness_code] at reading
  rw [window.failure_source]
  exact reading

theorem Window.witness_target_member (window : Window top placement base)
    {cutoff : N} {truth : N → Prop}
    (common : WindowTruth (SupportedAlgebra.algebra ladder top) (SupportedAlgebra.membership ladder top)
      placement cutoff base (position base 5) truth)
    (numbers : Fin 4 → N) (tag : Fin 6)
    (bounded : Tags.evenCode (code numbers (Syntax.witness ⟨tag.val+26,by omega⟩ Syntax.x Syntax.y)) (imageCode (numbers 1)) < cutoff) :
    truth (Tags.evenCode (code numbers (Syntax.witness ⟨tag.val+26,by omega⟩ Syntax.x Syntax.y)) (imageCode (numbers 1))) ↔
      CantorianSelectors.guarded ladder top ⟨tag.val+4,by omega⟩ (failureContext ladder top placement base (numbers 0) (numbers 1)) ∈
        CantorianSelectors.Context.failureTarget ladder top (failureContext ladder top placement base (numbers 0) (numbers 1)) := by
  have reading := window.member_at common (code numbers (Syntax.witness ⟨tag.val+26,by omega⟩ Syntax.x Syntax.y)) (imageCode (numbers 1)) bounded 1
  change truth (Tags.evenCode (code numbers (Syntax.witness ⟨tag.val+26,by omega⟩ Syntax.x Syntax.y)) (imageCode (numbers 1))) ↔
    evalAt ladder top placement base (code numbers (Syntax.witness ⟨tag.val+26,by omega⟩ Syntax.x Syntax.y)) 1 ∈
      objectExtension (pool ladder top) (books ladder top) (decoders ladder top)
        (evalAt ladder top placement base (imageCode (numbers 1)) 2) (level placement base 1) at reading
  rw [window.eval_witness_code] at reading
  rw [window.failure_target]
  exact reading

theorem Window.witness_edge (window : Window top placement base)
    {cutoff : N} {truth : N → Prop}
    (common : WindowTruth (SupportedAlgebra.algebra ladder top) (SupportedAlgebra.membership ladder top)
      placement cutoff base (position base 5) truth)
    (numbers : Fin 4 → N) (first second : Fin 6)
    (bounded : Tags.evenCode (code numbers (Syntax.pair (Syntax.witness ⟨first.val+26,by omega⟩ Syntax.x Syntax.y)
      (Syntax.witness ⟨second.val+26,by omega⟩ Syntax.x Syntax.y))) (numbers 0) < cutoff) :
    truth (Tags.evenCode (code numbers (Syntax.pair (Syntax.witness ⟨first.val+26,by omega⟩ Syntax.x Syntax.y)
      (Syntax.witness ⟨second.val+26,by omega⟩ Syntax.x Syntax.y))) (numbers 0)) ↔
      CantorianSelectors.Context.failureRelation ladder top (failureContext ladder top placement base (numbers 0) (numbers 1))
        (CantorianSelectors.guarded ladder top ⟨first.val+4,by omega⟩ (failureContext ladder top placement base (numbers 0) (numbers 1)))
        (CantorianSelectors.guarded ladder top ⟨second.val+4,by omega⟩ (failureContext ladder top placement base (numbers 0) (numbers 1))) := by
  have reading := window.member_at common (code numbers (Syntax.pair (Syntax.witness ⟨first.val+26,by omega⟩ Syntax.x Syntax.y)
    (Syntax.witness ⟨second.val+26,by omega⟩ Syntax.x Syntax.y))) (numbers 0) bounded 3
  have paired : evalAt ladder top placement base (code numbers (Syntax.pair (Syntax.witness ⟨first.val+26,by omega⟩ Syntax.x Syntax.y)
      (Syntax.witness ⟨second.val+26,by omega⟩ Syntax.x Syntax.y))) 3 =
      orderedObject ladder top (level placement base 1) (level placement base 2) (level placement base 3)
        (evalAt ladder top placement base (code numbers (Syntax.witness ⟨first.val+26,by omega⟩ Syntax.x Syntax.y)) 1)
        (evalAt ladder top placement base (code numbers (Syntax.witness ⟨second.val+26,by omega⟩ Syntax.x Syntax.y)) 1) :=
    window.eval_pair_code numbers _ _ 1
  change truth (Tags.evenCode (code numbers (Syntax.pair (Syntax.witness ⟨first.val+26,by omega⟩ Syntax.x Syntax.y)
    (Syntax.witness ⟨second.val+26,by omega⟩ Syntax.x Syntax.y))) (numbers 0)) ↔
      evalAt ladder top placement base (code numbers (Syntax.pair (Syntax.witness ⟨first.val+26,by omega⟩ Syntax.x Syntax.y)
        (Syntax.witness ⟨second.val+26,by omega⟩ Syntax.x Syntax.y))) 3 ∈
        objectExtension (pool ladder top) (books ladder top) (decoders ladder top)
          (evalAt ladder top placement base (numbers 0) 4) (level placement base 3) at reading
  rw [paired,window.eval_witness_code,window.eval_witness_code] at reading
  rw [window.failure_relation]
  exact reading

theorem Window.witness_equal (window : Window top placement base)
    {cutoff : N} {truth : N → Prop}
    (common : WindowTruth (SupportedAlgebra.algebra ladder top) (SupportedAlgebra.membership ladder top)
      placement cutoff base (position base 5) truth)
    (numbers : Fin 4 → N) (first second : Fin 6)
    (bounded : Tags.oddCode (code numbers (Syntax.witness ⟨first.val+26,by omega⟩ Syntax.x Syntax.y))
      (code numbers (Syntax.witness ⟨second.val+26,by omega⟩ Syntax.x Syntax.y)) < cutoff) :
    truth (Tags.oddCode (code numbers (Syntax.witness ⟨first.val+26,by omega⟩ Syntax.x Syntax.y))
      (code numbers (Syntax.witness ⟨second.val+26,by omega⟩ Syntax.x Syntax.y))) ↔
      CantorianSelectors.guarded ladder top ⟨first.val+4,by omega⟩ (failureContext ladder top placement base (numbers 0) (numbers 1)) =
      CantorianSelectors.guarded ladder top ⟨second.val+4,by omega⟩ (failureContext ladder top placement base (numbers 0) (numbers 1)) := by
  have reading := window.equal_at common (code numbers (Syntax.witness ⟨first.val+26,by omega⟩ Syntax.x Syntax.y))
    (code numbers (Syntax.witness ⟨second.val+26,by omega⟩ Syntax.x Syntax.y)) bounded 1
  change truth (Tags.oddCode (code numbers (Syntax.witness ⟨first.val+26,by omega⟩ Syntax.x Syntax.y))
    (code numbers (Syntax.witness ⟨second.val+26,by omega⟩ Syntax.x Syntax.y))) ↔
      evalAt ladder top placement base (code numbers (Syntax.witness ⟨first.val+26,by omega⟩ Syntax.x Syntax.y)) 1 =
      evalAt ladder top placement base (code numbers (Syntax.witness ⟨second.val+26,by omega⟩ Syntax.x Syntax.y)) 1 at reading
  rw [window.eval_witness_code,window.eval_witness_code] at reading
  exact reading

end OpenTuring.Theory.NF.FiniteAxioms.Evaluation.SupportedWindow
