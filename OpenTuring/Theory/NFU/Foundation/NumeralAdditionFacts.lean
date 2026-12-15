module
public import OpenTuring.Theory.NFU.Foundation.NumeralFunctionFacts
public import OpenTuring.Arithmetic.Interpretation.NumeralAddition

/-! Four actual fixed source arithmetic lemmas for the guarded addition
printer. They are proved in the fixed omega model and then quoted as
ordinary NFU + Infinity + CS derivations. -/
@[expose] public section
namespace OpenTuring.Theory.NFU.Foundation.PartitionNumerals
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory FFL.FirstOrder.Arithmetic
open OpenTuring.OmegaInterpretation OpenTuring.Arithmetic.Interpretation
open scoped FFL.FirstOrder.Arithmetic

def addZeroSentence : Sentence language :=
  “∀ e a b c, !predicateDef a → !predicateDef c → !fixedNumeralInterpretation.zero e b →
    !fixedNumeralInterpretation.eq e a c → !fixedNumeralInterpretation.add e a b c”

def addZeroOneSentence : Sentence language :=
  “∀ e a b c, !fixedNumeralInterpretation.zero e a → !fixedNumeralInterpretation.one e b →
    !fixedNumeralInterpretation.one e c → !fixedNumeralInterpretation.add e a b c”

def addOneCongSentence : Sentence language :=
  “∀ e a x b o c, !predicateDef a → !predicateDef x →
    !fixedNumeralInterpretation.one e b → !fixedNumeralInterpretation.one e o →
    !fixedNumeralInterpretation.eq e a x → !fixedNumeralInterpretation.add e x o c →
    !fixedNumeralInterpretation.add e a b c”

def addSuccessorSentence : Sentence language :=
  “∀ e a x y b c o p, !predicateDef a → !predicateDef x →
    !fixedNumeralInterpretation.one e o → !fixedNumeralInterpretation.one e p →
    !fixedNumeralInterpretation.add e a x y → !fixedNumeralInterpretation.add e x o b →
    !fixedNumeralInterpretation.add e y p c → !fixedNumeralInterpretation.add e a b c”

theorem proves_add_zero : withInfinityCS ⊢ addZeroSentence := by
  apply Theory.Proof.complete_on_eq_models.{0,0}
  intro V inhabited ambient equality axioms
  obtain ⟨model,infinity,cs⟩ := models_withInfinityCS_iff.mp axioms
  let : model.FixedPoint↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := model.fixed_foundationZF cs infinity
  have result : ∀ marker a b c : V,
      predicateDef.Evalb ![a] → predicateDef.Evalb ![c] →
      fixedNumeralInterpretation.zero.Evalb ![marker,b] →
      fixedNumeralInterpretation.eq.Evalb ![marker,a,c] →
      fixedNumeralInterpretation.add.Evalb ![marker,a,b,c] := by
    intro marker a b c pa pc zero equal
    obtain ⟨a,rfl⟩ := predicate_has_number model cs infinity a pa
    obtain ⟨c,rfl⟩ := predicate_has_number model cs infinity c pc
    obtain rfl := (zero_graph_value model cs infinity marker b).mp zero
    obtain rfl := (equality_graph_value model cs infinity marker a c).mp equal
    exact (add_graph_value model cs infinity marker _ a 0).mpr (by simp)
  simpa [addZeroSentence,models_iff] using result

theorem proves_add_zero_one : withInfinityCS ⊢ addZeroOneSentence := by
  apply Theory.Proof.complete_on_eq_models.{0,0}
  intro V inhabited ambient equality axioms
  obtain ⟨model,infinity,cs⟩ := models_withInfinityCS_iff.mp axioms
  let : model.FixedPoint↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := model.fixed_foundationZF cs infinity
  have result : ∀ marker a b c : V,
      fixedNumeralInterpretation.zero.Evalb ![marker,a] →
      fixedNumeralInterpretation.one.Evalb ![marker,b] →
      fixedNumeralInterpretation.one.Evalb ![marker,c] →
      fixedNumeralInterpretation.add.Evalb ![marker,a,b,c] := by
    intro marker a b c zero first second
    obtain rfl := (zero_graph_value model cs infinity marker a).mp zero
    obtain rfl := (one_graph_value model cs infinity marker b).mp first
    obtain rfl := (one_graph_value model cs infinity marker c).mp second
    exact (add_graph_value model cs infinity marker _ 0 1).mpr (by simp)
  simpa [addZeroOneSentence,models_iff] using result

theorem proves_add_one_congr : withInfinityCS ⊢ addOneCongSentence := by
  apply Theory.Proof.complete_on_eq_models.{0,0}
  intro V inhabited ambient equality axioms
  obtain ⟨model,infinity,cs⟩ := models_withInfinityCS_iff.mp axioms
  let : model.FixedPoint↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := model.fixed_foundationZF cs infinity
  have result : ∀ marker a x b o c : V,
      predicateDef.Evalb ![a] → predicateDef.Evalb ![x] →
      fixedNumeralInterpretation.one.Evalb ![marker,b] →
      fixedNumeralInterpretation.one.Evalb ![marker,o] →
      fixedNumeralInterpretation.eq.Evalb ![marker,a,x] →
      fixedNumeralInterpretation.add.Evalb ![marker,x,o,c] →
      fixedNumeralInterpretation.add.Evalb ![marker,a,b,c] := by
    intro marker a x b o c pa px first second equal addition
    obtain ⟨a,rfl⟩ := predicate_has_number model cs infinity a pa
    obtain ⟨x,rfl⟩ := predicate_has_number model cs infinity x px
    obtain rfl := (one_graph_value model cs infinity marker b).mp first
    obtain rfl := (one_graph_value model cs infinity marker o).mp second
    obtain rfl := (equality_graph_value model cs infinity marker a x).mp equal
    exact addition
  simpa [addOneCongSentence,models_iff] using result

theorem proves_add_successor : withInfinityCS ⊢ addSuccessorSentence := by
  apply Theory.Proof.complete_on_eq_models.{0,0}
  intro V inhabited ambient equality axioms
  obtain ⟨model,infinity,cs⟩ := models_withInfinityCS_iff.mp axioms
  let : model.FixedPoint↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := model.fixed_foundationZF cs infinity
  have result : ∀ marker a x y b c o p : V,
      predicateDef.Evalb ![a] → predicateDef.Evalb ![x] →
      fixedNumeralInterpretation.one.Evalb ![marker,o] →
      fixedNumeralInterpretation.one.Evalb ![marker,p] →
      fixedNumeralInterpretation.add.Evalb ![marker,a,x,y] →
      fixedNumeralInterpretation.add.Evalb ![marker,x,o,b] →
      fixedNumeralInterpretation.add.Evalb ![marker,y,p,c] →
      fixedNumeralInterpretation.add.Evalb ![marker,a,b,c] := by
    intro marker a x y b c o p pa px first second ay xb yc
    obtain ⟨a,rfl⟩ := predicate_has_number model cs infinity a pa
    obtain ⟨x,rfl⟩ := predicate_has_number model cs infinity x px
    obtain rfl := (one_graph_value model cs infinity marker o).mp first
    obtain rfl := (one_graph_value model cs infinity marker p).mp second
    obtain rfl := (add_graph_value model cs infinity marker y a x).mp ay
    obtain rfl := (add_graph_value model cs infinity marker b x 1).mp xb
    obtain rfl := (add_graph_value model cs infinity marker c (a+x) 1).mp yc
    exact (add_graph_value model cs infinity marker _ a (x+1)).mpr
      (congrArg (fun n => n.val.val) (add_assoc a x 1))
  simpa [addSuccessorSentence,models_iff] using result

def additionSentences : List (Sentence language) :=
  [addZeroSentence,addZeroOneSentence,addOneCongSentence,addSuccessorSentence]

theorem additionSentence_proof {sentence : Sentence language}
    (member : sentence ∈ additionSentences) : withInfinityCS ⊢ sentence := by
  simp only [additionSentences,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact proves_add_zero
  · exact proves_add_zero_one
  · exact proves_add_one_congr
  · exact proves_add_successor

theorem additionFacts_of_stock {T : Theory language}
    (stock : ∀ sentence ∈ additionSentences, T ⊢ sentence) :
    NumeralPrinter.AdditionFacts fixedNumeralInterpretation predicateDef T := by
  refine ⟨stock addZeroSentence ?_,stock addZeroOneSentence ?_,
    stock addOneCongSentence ?_,stock addSuccessorSentence ?_⟩
  all_goals simp [additionSentences]

end OpenTuring.Theory.NFU.Foundation.PartitionNumerals
