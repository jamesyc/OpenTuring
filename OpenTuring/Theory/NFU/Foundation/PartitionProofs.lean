module
public import OpenTuring.Theory.NFU.Foundation.PartitionSemantics
public import OpenTuring.Theory.NFU.Foundation.InfinityCS
public import OpenTuring.SetTheory.Omega.Domain

/-! The first two fixed source proofs for the local partition printer.
These are ordinary derivations of two closed NFU + Infinity + CS sentences.
The successor sentence is uniform over all internal indices; it is not an
external iteration indexed by Lean naturals. -/
@[expose] public section
namespace OpenTuring.Theory.NFU.Foundation.PartitionSyntax
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open GraphSyntax
open OpenTuring.SetTheory.Membership

def zeroDef : Semisentence language 1 :=
  fixedInterpretation.translate OpenTuring.OmegaInterpretation.zeroGraph

def successorDef : Semisentence language 2 :=
  fixedInterpretation.translate OpenTuring.OmegaInterpretation.succGraph

def zeroSentence : Sentence language :=
  “∀ z, !graphFixedDef z → !zeroDef z → !partitionDef z”

def successorSentence : Sentence language :=
  “∀ n, !graphFixedDef n → ∀ next, !graphFixedDef next →
    !successorDef next n → !partitionDef n → !partitionDef next”

variable {V : Type} [Nonempty V] [ambient : Tarski.Structure language V]
variable [Tarski.Structure.Eq language V]
variable (model : NFU.SetModel (setPredicate ambient) (membership ambient))
variable (cs : OpenTuring.SetTheory.Cantorian.Axiom (membership ambient))
variable (infinity : AdjunctionInfinity (membership ambient))

include infinity in
theorem zero_value (x : model.FixedPoint) :
    zeroDef.Evalb ![x.val] ↔ x = (model.fixedSquareContext cs).empty := by
  let : model.FixedPoint↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := model.fixed_foundationZF cs infinity
  have reading := (fixed_translate_one model OpenTuring.OmegaInterpretation.zeroGraph x).trans
    (OpenTuring.OmegaInterpretation.zero_eval ![x])
  simpa [zeroDef, Function.comp_def,
    (model.fixedSquareContext cs).foundation_empty_eq (fun _ _ => Iff.rfl)] using reading

include infinity in
theorem successor_value (next n : model.FixedPoint) :
    successorDef.Evalb ![next.val,n.val] ↔ next = (model.fixedSquareContext cs).succ n := by
  let : model.FixedPoint↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := model.fixed_foundationZF cs infinity
  have same : (model.fixedSquareContext cs).succ n = SetTheory.succ n := by
    apply mem_ext_iff.mpr
    intro x
    apply ((model.fixedSquareContext cs).mem_succ n x).trans
    change (x ∈ n ∨ x = n) ↔ x ∈ SetTheory.succ n
    exact or_comm.trans mem_succ_iff.symm
  have reading := (fixed_translate_two model OpenTuring.OmegaInterpretation.succGraph next n).trans
    (OpenTuring.OmegaInterpretation.succ_eval ![next,n])
  simpa [successorDef, Function.comp_def, same] using reading

include model cs infinity in
theorem zero_sentence_valid : V↓[language] ⊧ zeroSentence := by
  simpa [zeroSentence, models_iff, graphFixed_defines model |>.iff,
    forall_fixed_iff model, zero_value model cs infinity, partition_value model cs infinity]
    using model.fixed_partition_zero cs

include model cs infinity in
theorem successor_sentence_valid : V↓[language] ⊧ successorSentence := by
  simpa [successorSentence, models_iff, graphFixed_defines model |>.iff,
    forall_fixed_iff model, successor_value model cs infinity, partition_value model cs infinity]
    using (fun n : model.FixedPoint => model.fixed_partition_succ cs (n := n))

/-- One actual fixed source derivation for the zero partition assertion. -/
theorem proves_zero : withInfinityCS ⊢ zeroSentence := by
  apply Theory.Proof.complete_on_eq_models.{0,0}
  intro V inhabited ambient equality axioms
  obtain ⟨model,infinity,cs⟩ := models_withInfinityCS_iff.mp axioms
  exact zero_sentence_valid model cs infinity

/-- One actual fixed source derivation for the uniform successor step. -/
theorem proves_successor : withInfinityCS ⊢ successorSentence := by
  apply Theory.Proof.complete_on_eq_models.{0,0}
  intro V inhabited ambient equality axioms
  obtain ⟨model,infinity,cs⟩ := models_withInfinityCS_iff.mp axioms
  exact successor_sentence_valid model cs infinity

end OpenTuring.Theory.NFU.Foundation.PartitionSyntax
