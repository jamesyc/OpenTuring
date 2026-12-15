module
public import OpenTuring.Theory.NFU.Foundation.PartitionPrinter
public import OpenTuring.Arithmetic.Interpretation.NumeralFunctionality
public import OpenTuring.Arithmetic.Interpretation.DirectPointFacts

/-! Actual guarded arithmetic functionality facts in the NFU source.
All graph inputs are represented numbers. The proofs use the existing
direct reading of the fixed-domain omega model. -/
@[expose] public section
namespace OpenTuring.Theory.NFU.Foundation.PartitionNumerals
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory FFL.FirstOrder.Arithmetic
open OpenTuring.OmegaInterpretation OpenTuring.Arithmetic.Interpretation
open scoped FFL.FirstOrder.Arithmetic

def zeroFunctionSentence : Sentence language :=
  “∀ e y z, !fixedNumeralInterpretation.zero e y → !fixedNumeralInterpretation.zero e z →
    !fixedNumeralInterpretation.eq e y z”

def oneFunctionSentence : Sentence language :=
  “∀ e y z, !fixedNumeralInterpretation.one e y → !fixedNumeralInterpretation.one e z →
    !fixedNumeralInterpretation.eq e y z”

def addFunctionSentence : Sentence language :=
  “∀ e a b c d y z, !predicateDef a → !predicateDef b → !predicateDef c → !predicateDef d →
    !fixedNumeralInterpretation.eq e a c → !fixedNumeralInterpretation.eq e b d →
    !fixedNumeralInterpretation.add e a b y → !fixedNumeralInterpretation.add e c d z →
    !fixedNumeralInterpretation.eq e y z”

section Semantics
variable {V : Type} [Nonempty V] [ambient : Tarski.Structure language V]
variable [Tarski.Structure.Eq language V]
variable (model : NFU.SetModel (setPredicate ambient) (membership ambient))
variable (cs : OpenTuring.SetTheory.Cantorian.Axiom (membership ambient))
variable (infinity : OpenTuring.SetTheory.Membership.AdjunctionInfinity (membership ambient))
variable [model.FixedPoint↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
local notation "N" => arithmeticTranslation.Model model.FixedPoint
include model cs infinity

omit [model.FixedPoint↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
theorem equality_graph_value (marker : V) (a b : N) :
    fixedNumeralInterpretation.eq.Evalb ![marker,a.val.val,b.val.val] ↔ a = b := by
  let : model.FixedPoint↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := model.fixed_foundationZF cs infinity
  exact ofDirect_equality_points (fixedArithmeticReading model cs infinity) marker a b

omit [model.FixedPoint↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
theorem predicate_has_number (value : V) (valid : predicateDef.Evalb ![value]) :
    ∃ n : N, n.val.val = value := by
  let : model.FixedPoint↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := model.fixed_foundationZF cs infinity
  have domain : fixedArithmetic.domain.val ![value] :=
    (show fixedArithmetic.domain.val ![value] ∧
      PartitionSyntax.partitionDef.Evalb ![value] from by simpa [predicateDef] using valid).1
  exact ((fixedArithmeticReading model cs infinity).domain value).mp domain

end Semantics

theorem proves_zero_function : withInfinityCS ⊢ zeroFunctionSentence := by
  apply Theory.Proof.complete_on_eq_models.{0,0}
  intro V inhabited ambient equality axioms
  obtain ⟨model,infinity,cs⟩ := models_withInfinityCS_iff.mp axioms
  let : model.FixedPoint↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := model.fixed_foundationZF cs infinity
  have result : ∀ marker y z : V,
      fixedNumeralInterpretation.zero.Evalb ![marker,y] →
      fixedNumeralInterpretation.zero.Evalb ![marker,z] →
      fixedNumeralInterpretation.eq.Evalb ![marker,y,z] := by
    intro marker y z first second
    obtain rfl := (zero_graph_value model cs infinity marker y).mp first
    obtain rfl := (zero_graph_value model cs infinity marker z).mp second
    exact (equality_graph_value model cs infinity marker 0 0).mpr rfl
  simpa [zeroFunctionSentence,models_iff] using result

theorem proves_one_function : withInfinityCS ⊢ oneFunctionSentence := by
  apply Theory.Proof.complete_on_eq_models.{0,0}
  intro V inhabited ambient equality axioms
  obtain ⟨model,infinity,cs⟩ := models_withInfinityCS_iff.mp axioms
  let : model.FixedPoint↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := model.fixed_foundationZF cs infinity
  have result : ∀ marker y z : V,
      fixedNumeralInterpretation.one.Evalb ![marker,y] →
      fixedNumeralInterpretation.one.Evalb ![marker,z] →
      fixedNumeralInterpretation.eq.Evalb ![marker,y,z] := by
    intro marker y z first second
    obtain rfl := (one_graph_value model cs infinity marker y).mp first
    obtain rfl := (one_graph_value model cs infinity marker z).mp second
    exact (equality_graph_value model cs infinity marker 1 1).mpr rfl
  simpa [oneFunctionSentence,models_iff] using result

theorem proves_add_function : withInfinityCS ⊢ addFunctionSentence := by
  apply Theory.Proof.complete_on_eq_models.{0,0}
  intro V inhabited ambient equality axioms
  obtain ⟨model,infinity,cs⟩ := models_withInfinityCS_iff.mp axioms
  let : model.FixedPoint↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := model.fixed_foundationZF cs infinity
  have result : ∀ marker a b c d y z : V,
      predicateDef.Evalb ![a] → predicateDef.Evalb ![b] →
      predicateDef.Evalb ![c] → predicateDef.Evalb ![d] →
      fixedNumeralInterpretation.eq.Evalb ![marker,a,c] →
      fixedNumeralInterpretation.eq.Evalb ![marker,b,d] →
      fixedNumeralInterpretation.add.Evalb ![marker,a,b,y] →
      fixedNumeralInterpretation.add.Evalb ![marker,c,d,z] →
      fixedNumeralInterpretation.eq.Evalb ![marker,y,z] := by
    intro marker a b c d y z pa pb pc pd ac bd first second
    obtain ⟨a,rfl⟩ := predicate_has_number model cs infinity a pa
    obtain ⟨b,rfl⟩ := predicate_has_number model cs infinity b pb
    obtain ⟨c,rfl⟩ := predicate_has_number model cs infinity c pc
    obtain ⟨d,rfl⟩ := predicate_has_number model cs infinity d pd
    obtain rfl := (equality_graph_value model cs infinity marker a c).mp ac
    obtain rfl := (equality_graph_value model cs infinity marker b d).mp bd
    obtain rfl := (add_graph_value model cs infinity marker y a b).mp first
    obtain rfl := (add_graph_value model cs infinity marker z a b).mp second
    exact (equality_graph_value model cs infinity marker (a+b) (a+b)).mpr rfl
  simpa [addFunctionSentence,models_iff] using result

def functionSentences : List (Sentence language) :=
  [zeroFunctionSentence,oneFunctionSentence,addFunctionSentence]

theorem functionSentence_proof {sentence : Sentence language}
    (member : sentence ∈ functionSentences) : withInfinityCS ⊢ sentence := by
  simp only [functionSentences,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl
  · exact proves_zero_function
  · exact proves_one_function
  · exact proves_add_function

theorem functionFacts_of_stock {T : Theory language}
    (stock : ∀ sentence ∈ functionSentences, T ⊢ sentence) :
    NumeralPrinter.FunctionFacts fixedNumeralInterpretation predicateDef T := by
  refine ⟨stock zeroFunctionSentence ?_,stock oneFunctionSentence ?_,
    stock addFunctionSentence ?_⟩
  all_goals simp [functionSentences]

end OpenTuring.Theory.NFU.Foundation.PartitionNumerals
