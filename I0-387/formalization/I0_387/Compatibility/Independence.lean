module
public import OpenTuring.Theory.I0.ZFC
public import I0_387.Statement
public import I0_387.Compatibility.Model
public import OpenTuring.SetTheory.Omega.ProofTransport

/-! Interpret the exact public claim in Foundation's models of ZFC + I₀. -/
@[expose] public section
namespace I0_387.Standalone
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.SetTheory
open scoped FFL.FirstOrder.Arithmetic
open OpenTuring.Theory.I0 (zfcI0 properUltrapowerSentence)
open I0451.Logic (NamedFormula)
open I0451.Standalone
open OpenTuring.OmegaInterpretation

attribute [local irreducible] properUltrapowerSentence

theorem models_iff {V : Type} [SetStructure V] [Nonempty V] :
    Models (fun (x y : V) => x ∈ y) ↔ V↓[ℒₛₑₜ] ⊧* zfcI0 := by
  constructor
  · rintro ⟨zf, ac, i0⟩
    constructor
    rintro σ ((base | choice) | rank)
    · exact (zf_of_model zf).models_set base
    · change σ = Axiom.choice at choice
      subst σ
      exact choice_iff.mp ac
    · change σ = properUltrapowerSentence at rank
      subst σ
      let env : Nat → V := fun _ => Classical.arbitrary V
      exact (ofFoundationSentence_eval _ env).mp (i0 env)
  · intro h
    letI : V↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := models_of_subtheory (U := zfcI0) h
    exact ⟨model_of_zf, choice_iff.mpr (h.models_set (.inl (.inr rfl))),
      fun env => (ofFoundationSentence_eval _ env).mpr (h.models_set (.inr rfl))⟩

private theorem provable_of_interpretation {f : NamedFormula} {φ : SetTheorySentence}
    (interpret : ∀ (V : Type) [SetStructure V] [Nonempty V] (s : Nat → V),
      eval (fun x y : V => x ∈ y) s f ↔ V↓[ℒₛₑₜ] ⊧ φ) : Provable f ↔ zfcI0 ⊢ φ := by
  constructor
  · intro valid
    apply SetTheory.complete.{0}
    intro V _ _ h
    let s : Nat → V := fun _ => Classical.arbitrary V
    exact (interpret V s).mp (valid V _ inferInstance (models_iff.mpr h) s)
  · intro proof V E nonempty model s
    letI : Nonempty V := nonempty
    letI : SetStructure V := ⟨fun a b => E b a⟩
    exact (interpret V s).mpr (models_of_provable (models_iff.mp model) proof)

theorem provable_iff (φ : SetTheorySentence) : Provable (ofFoundationSentence φ) ↔ zfcI0 ⊢ φ :=
  provable_of_interpretation fun _ _ _ s => ofFoundationSentence_eval _ s

theorem provable_negation_iff (φ : SetTheorySentence) :
    Provable (.imp (ofFoundationSentence φ) .falsity) ↔ zfcI0 ⊢ ∼φ :=
  provable_of_interpretation fun V _ _ s => by
    simp only [eval, FFL.FirstOrder.models_iff, Semiformula.Realize,
      LogicalConnective.HomClass.map_neg, LogicalConnective.Prop.neg_eq]
    exact not_congr (ofFoundationSentence_eval _ _)

theorem consistent_iff : (¬Provable .falsity) ↔ Consistent zfcI0 :=
  (not_congr (provable_of_interpretation (φ := ⊥) (fun _ _ _ _ => Iff.rfl))).trans
    consistent_iff_unprovable_bot.symm

def setHalting : SetTheorySentence := arithmeticTranslation.translate arithmeticHalting.val

theorem halting_representation :
    RepresentsArithmetic haltingArithmetic (ofFoundationSentence setHalting) := by
  refine ⟨haltingArithmetic_bound, ofFoundationSentence_closed _, ?_⟩
  intro V E ne model env values natural
  letI : Nonempty V := ne
  letI : SetStructure V := ⟨fun a b => E b a⟩
  letI : V↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := zf_of_model model
  have read := OpenTuring.FirstOrder.DirectTranslation.Model.translate_iff
    (π := arithmeticTranslation) (M := V) (σ := arithmeticHalting.val)
  rw [interpreted_structure_eq_standard (V := V)] at read
  refine (ofFoundationSentence_eval _ env).trans (read.trans ?_)
  rw [FFL.FirstOrder.models_iff, Semiformula.Realize, ← Semiformula.Evalb.eq_1]
  exact (haltingArithmetic_internal values natural).symm

private theorem sound_consistent (sound : SigmaOneSound) : ¬Provable .falsity := by
  let p : SigmaFormula := .atom .zero .zero true false
  have repr : RepresentsArithmetic p .falsity := by
    refine ⟨⟨trivial, trivial⟩, rfl, ?_⟩
    intro V E _ model env values _
    refine ⟨False.elim, ?_⟩
    rintro ⟨x,y,hx,hy,different⟩
    apply different
    apply model.extensionality
    exact fun z => iff_of_false (hx z) (hy z)
  intro inconsistent
  exact (sound p .falsity repr inconsistent (fun _ => 0)) rfl

/-- Both independence conclusions follow from the two consistency implications
for the concrete halting sentence. -/
theorem exactClaim_of_consistency
    (nonhalting : Consistent zfcI0 → ¬blankHalts)
    (unprovable : Consistent zfcI0 → zfcI0 ⊬ ∼setHalting) : ExactClaim := by
  let h := ofFoundationSentence setHalting
  have neg (c : ¬Provable .falsity) : ¬Provable (.imp h .falsity) :=
    fun proof => unprovable (consistent_iff.mp c) ((provable_negation_iff _).mp proof)
  refine ⟨haltingArithmetic_correct, h, halting_representation, ?_, ?_⟩
  · exact fun c => ⟨nonhalting (consistent_iff.mp c), neg c⟩
  · intro sound
    have c := sound_consistent sound
    exact ⟨fun proof => nonhalting (consistent_iff.mp c) ((haltingArithmetic_correct _).mp
      (sound _ h halting_representation proof (fun _ => 0))), neg c⟩

end I0_387.Standalone
