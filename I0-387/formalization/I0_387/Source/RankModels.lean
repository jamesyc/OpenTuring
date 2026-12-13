module
public import I0_387.Source.WellFoundedGame
public import I0_387.Source.Collection
public import I0_387.Source.SearchAxioms
public import OpenTuring.Arithmetic.Interpretation.CompanionSemantics
public import OpenTuring.SetTheory.Omega.WellFoundedReader
public import OpenTuring.SetTheory.Omega.ProofTransport
public import OpenTuring.SetTheory.Rank.FoundationRankChoice

/-! Arithmetic consequences of the rank theory hold in the well-founded part
of every model of the proof search. -/
@[expose] public section
namespace I0_387.Source.RankModels
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.SetTheory
open I0_387Native OpenTuring.GateModel OpenTuring.SetTheory.Rank OpenTuring.SetTheory.Choice
open OpenTuring.OmegaInterpretation OpenTuring.Arithmetic.Interpretation
local notation "native" => CalculusConfig.revised
local notation "U" => CalculusConfig.revised.searchedTheory

section
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* NativeTheory.theory native]
local instance nativeBase : ZFWithoutFoundationWithTransitiveSupersets V := Collection.nativeZFMinus native

theorem wellFounded_model : (WFPart V)↓[ℒₛₑₜ] ⊧* rankChoiceTheory := by
  let v : Nat → V := fun _ => Classical.arbitrary V
  let E := fun x y : V => x ∈ y
  have irr := NativeTheory.irrefl (C := native) (V := V)
  have ch := NativeTheory.choice (C := native) (V := V) v
  rw [CalculusConfig.revised_choice] at ch
  change NativeSemantics.Eval E v (choice.code nativeOps) at ch
  rw [← NativeSemantics.code_native] at ch
  have raw := (choice_iff E irr v).mp ((NativeSemantics.eval_code _ _ _).mp ch)
  have dc := pointed_of_directed (V := WFPart V) (wf_choice raw)
  have rk := NativeTheory.rank (C := native) (V := V) v
  rw [CalculusConfig.revised_rank] at rk
  change NativeSemantics.Eval E v (revised.rank.code nativeOps) at rk
  rw [← NativeSemantics.code_native] at rk
  exact models_rankChoiceTheory dc (WellFoundedPositions.wf_rank irr dc
    ((rank387_iff E irr v).mp ((NativeSemantics.eval_code _ _ _).mp rk)))
end

local instance : NativeTheory.theory native ⪯ U := SearchAxioms.native_weaker_than_searched native

noncomputable abbrev companion := Companion.theory WellFoundedReader.reader U

theorem interpretation_facts : InterpFacts WellFoundedReader.reader U := by
  apply facts_of_total_readings
  intro V _ _ model
  letI := models_of_subtheory (T := NativeTheory.theory native) model
  letI : ZFWithoutFoundationWithTransitiveSupersets V := Collection.nativeZFMinus native
  exact ⟨arithmeticTranslation.Model (WFPart V),inferInstance,WellFoundedReader.number,WellFoundedReader.reads⟩

theorem admits_rank_arithmetic {σ : ArithmeticSentence}
    (proof : rankChoiceTheory ⊢ arithmeticTranslation.translate σ) : companion ⊢ σ := by
  apply Companion.theory_admits
  apply SetTheory.complete.{0}
  intro V _ _ model
  letI := models_of_subtheory (T := NativeTheory.theory native) model
  letI : ZFWithoutFoundationWithTransitiveSupersets V := Collection.nativeZFMinus native
  have translated := models_of_provable (wellFounded_model (V := V)) proof
  have read := OpenTuring.FirstOrder.DirectTranslation.Model.translate_iff
    (π := arithmeticTranslation) (M := WFPart V) (σ := σ)
  rw [interpreted_structure_eq_standard] at read
  apply (Companion.models_translated WellFoundedReader.number _ (fun e _ => WellFoundedReader.reads e) σ).mpr
    (read.mp translated)
  exact ⟨Classical.arbitrary V, trivial⟩

instance companion_extends_PA : 𝗣𝗔 ⪯ companion :=
  WeakerThan.ofAxm! fun h => admits_rank_arithmetic (WeakerThan.pbl (pa_proof_to_zf (by_axm h)))

end I0_387.Source.RankModels
