module
public import OpenTuring.Theory.NFU.Foundation.FixedArithmeticReading
public import OpenTuring.Theory.NFU.Foundation.PartitionProofs
public import OpenTuring.FirstOrder.DirectTranslation.GuardedReading
public import OpenTuring.Arithmetic.Interpretation.NumeralPrinter
public import OpenTuring.Theory.NFU.Foundation.Coding

/-! Actual fixed source proofs used by the uniform partition printer.
The predicate includes the arithmetic-domain guard. The three proofs use
the already proved partition zero/successor theorems in the same fixed
omega domain; they assert no induction for the class partition formula. -/
@[expose] public section
namespace OpenTuring.Theory.NFU.Foundation.PartitionNumerals
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.FirstOrder OpenTuring.OmegaInterpretation
open OpenTuring.Arithmetic.Interpretation
open scoped FFL.FirstOrder.Arithmetic

def predicateDef : Semisentence language 1 :=
  “n. %fixedArithmetic.domain n ∧ !PartitionSyntax.partitionDef n”

def zeroSentence : Sentence language :=
  “∀ e y, !fixedNumeralInterpretation.zero e y → !predicateDef y”

def oneSentence : Sentence language :=
  “∀ e y, !fixedNumeralInterpretation.one e y → !predicateDef y”

def successorSentence : Sentence language :=
  “∀ e a b y, !predicateDef a → !fixedNumeralInterpretation.one e b →
    !fixedNumeralInterpretation.add e a b y → !predicateDef y”

section Semantics
variable {V : Type} [Nonempty V] [ambient : Tarski.Structure language V]
variable [Tarski.Structure.Eq language V]
variable (model : NFU.SetModel (setPredicate ambient) (membership ambient))
variable (cs : OpenTuring.SetTheory.Cantorian.Axiom (membership ambient))
variable (infinity : OpenTuring.SetTheory.Membership.AdjunctionInfinity (membership ambient))

variable [model.FixedPoint↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

local notation "N" => arithmeticTranslation.Model model.FixedPoint
local notation "K" => model.fixedSquareContext cs
local notation "reading" => fixedArithmeticReading model cs infinity

include model cs infinity

omit [model.FixedPoint↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
theorem predicate_value (n : N) :
    predicateDef.Evalb ![n.val.val] ↔ (K).PartitionProperty n.val := by
  let : model.FixedPoint↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := model.fixed_foundationZF cs infinity
  have inside := (reading).domainAt n
  change fixedArithmetic.domain.val ![n.val.val] at inside
  have normalized : predicateDef.Evalb ![n.val.val] ↔
      fixedArithmetic.domain.val ![n.val.val] ∧
      PartitionSyntax.partitionDef.Evalb ![n.val.val] := by simp [predicateDef]
  exact normalized.trans ⟨fun valid =>
    (PartitionSyntax.partition_value model cs infinity n.val).mp valid.2,
    fun valid => ⟨inside,(PartitionSyntax.partition_value model cs infinity n.val).mpr valid⟩⟩

theorem zero_graph_value (marker output : V) :
    fixedNumeralInterpretation.zero.Evalb ![marker,output] ↔ output = (0 : N).val.val := by
  have result := (reading).guarded_function .zero ![] output
  change _ ↔ output = (reading).embed (0 : N) at result
  simpa [fixedNumeralInterpretation,ofDirect,Arithmetic.standardModel,
    fixedArithmeticReading_embed,Matrix.comp_vecCons',Matrix.constant_eq_singleton,
    model_zero_value,zero_def]
    using result

theorem one_graph_value (marker output : V) :
    fixedNumeralInterpretation.one.Evalb ![marker,output] ↔ output = (1 : N).val.val := by
  have result := (reading).guarded_function .one ![] output
  change _ ↔ output = (reading).embed (1 : N) at result
  simpa [fixedNumeralInterpretation,ofDirect,Arithmetic.standardModel,
    fixedArithmeticReading_embed,Matrix.comp_vecCons',Matrix.constant_eq_singleton,
    model_one_value,one_def,zero_def]
    using result

theorem add_graph_value (marker output : V) (a b : N) :
    fixedNumeralInterpretation.add.Evalb ![marker,a.val.val,b.val.val,output] ↔
      output = (a + b).val.val := by
  have result := (reading).guarded_function .add ![a,b] output
  change _ ↔ output = (reading).embed (a + b) at result
  simpa [fixedNumeralInterpretation,ofDirect,Arithmetic.standardModel,
    fixedArithmeticReading_embed,Matrix.comp_vecCons',Matrix.constant_eq_singleton,
    model_add_value]
    using result

omit [Tarski.Structure.Eq language V] infinity in
theorem fixed_successor_eq (n : model.FixedPoint) : (K).succ n = SetTheory.succ n := by
  apply mem_ext_iff.mpr
  intro x
  apply ((K).mem_succ n x).trans
  change (x ∈ n ∨ x = n) ↔ x ∈ SetTheory.succ n
  exact or_comm.trans mem_succ_iff.symm

omit [Tarski.Structure.Eq language V] infinity in
theorem numeric_zero_partition : (K).PartitionProperty (0 : N).val := by
  have same : (0 : N).val = (K).empty := by
    rw [val_zero,zero_def]
    exact ((K).foundation_empty_eq (fun _ _ => Iff.rfl)).symm
  rw [same]
  exact model.fixed_partition_zero cs

omit [Tarski.Structure.Eq language V] infinity in
theorem numeric_successor_partition (n : N) (previous : (K).PartitionProperty n.val) :
    (K).PartitionProperty (n + 1).val := by
  rw [val_add_one,← fixed_successor_eq model cs]
  exact model.fixed_partition_succ cs previous

theorem zero_valid : V↓[language] ⊧ zeroSentence := by
  have result : ∀ marker output : V,
      fixedNumeralInterpretation.zero.Evalb ![marker,output] → predicateDef.Evalb ![output] := by
    intro marker output graph
    obtain rfl := (zero_graph_value model cs infinity marker output).mp graph
    exact (predicate_value model cs infinity 0).mpr (numeric_zero_partition model cs)
  simpa [zeroSentence,models_iff] using result

theorem one_valid : V↓[language] ⊧ oneSentence := by
  have result : ∀ marker output : V,
      fixedNumeralInterpretation.one.Evalb ![marker,output] → predicateDef.Evalb ![output] := by
    intro marker output graph
    obtain rfl := (one_graph_value model cs infinity marker output).mp graph
    apply (predicate_value model cs infinity 1).mpr
    have step := numeric_successor_partition model cs 0
      (numeric_zero_partition model cs)
    simpa using step
  simpa [oneSentence,models_iff] using result

theorem successor_valid : V↓[language] ⊧ successorSentence := by
  have result : ∀ marker a b output : V,
    predicateDef.Evalb ![a] → fixedNumeralInterpretation.one.Evalb ![marker,b] →
      fixedNumeralInterpretation.add.Evalb ![marker,a,b,output] → predicateDef.Evalb ![output] := by
    intro marker a b output previous one addition
    have domain : fixedArithmetic.domain.val ![a] :=
      (show fixedArithmetic.domain.val ![a] ∧
        PartitionSyntax.partitionDef.Evalb ![a] from by simpa [predicateDef] using previous).1
    obtain ⟨n,same⟩ := ((reading).domain a).mp domain
    change n.val.val = a at same
    subst a
    obtain rfl := (one_graph_value model cs infinity marker b).mp one
    obtain rfl := (add_graph_value model cs infinity marker output n 1).mp addition
    exact (predicate_value model cs infinity (n + 1)).mpr
      (numeric_successor_partition model cs n
        ((predicate_value model cs infinity n).mp previous))
  simpa [successorSentence,models_iff] using result

end Semantics

theorem proves_zero : withInfinityCS ⊢ zeroSentence := by
  apply Theory.Proof.complete_on_eq_models.{0,0}
  intro V inhabited ambient equality axioms
  obtain ⟨model,infinity,cs⟩ := models_withInfinityCS_iff.mp axioms
  let : model.FixedPoint↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := model.fixed_foundationZF cs infinity
  exact zero_valid model cs infinity

theorem proves_one : withInfinityCS ⊢ oneSentence := by
  apply Theory.Proof.complete_on_eq_models.{0,0}
  intro V inhabited ambient equality axioms
  obtain ⟨model,infinity,cs⟩ := models_withInfinityCS_iff.mp axioms
  let : model.FixedPoint↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := model.fixed_foundationZF cs infinity
  exact one_valid model cs infinity

theorem proves_successor : withInfinityCS ⊢ successorSentence := by
  apply Theory.Proof.complete_on_eq_models.{0,0}
  intro V inhabited ambient equality axioms
  obtain ⟨model,infinity,cs⟩ := models_withInfinityCS_iff.mp axioms
  let : model.FixedPoint↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := model.fixed_foundationZF cs infinity
  exact successor_valid model cs infinity

theorem predicateFacts : NumeralPrinter.PredicateFacts fixedNumeralInterpretation
    predicateDef withInfinityCS := ⟨proves_zero,proves_one,proves_successor⟩

end OpenTuring.Theory.NFU.Foundation.PartitionNumerals
