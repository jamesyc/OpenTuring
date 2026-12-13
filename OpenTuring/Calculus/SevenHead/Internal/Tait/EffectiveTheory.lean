module
public import OpenTuring.Calculus.SevenHead.Internal.Tait.Instance
public import OpenTuring.Arithmetic.Presentation.EnumeratedTheory
public import Foundation.FirstOrder.Arithmetic.Bootstrapping.DerivabilityCondition.D1

/-! A seven-head calculus with a parameter-free Σ₁ provability presentation gives a
Δ₁ theory. Its Foundation refutations and the calculus's own refutations agree in each
PA model. General first-order definability of `IntLogic.Pr` alone does not supply this
effective presentation. -/
@[expose] public section
namespace OpenTuring.Internal.Tait

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open OpenTuring.Calculus.SevenHead.Generic OpenTuring.Arithmetic.Craig

noncomputable def compiledSentence (D : 𝚺ᴬ₁.Semisentence 1) : 𝚺ᴬ₁.Semisentence 1 :=
  .mkSigma “p. ∃ q, !chiSDef q 0 p ∧ !D q”

noncomputable abbrev effectiveTheory (D : 𝚺ᴬ₁.Semisentence 1) :=
  enumeratedTheory (compiledSentence D) ℒₛₑₜ

namespace IntLogic

section Presentation
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
  {Presentation : Type} [ProvabilityPresentation V Presentation] (L : IntLogic V Presentation)

/-- An effective presentation is additional data, separate from arbitrary first-order
definability with model parameters. The equivalence is required in the current model. -/
class Sigma1Presentation where
  formula : 𝚺ᴬ₁.Semisentence 1
  represents (p : V) : formula.val.Evalb ![p] ↔ L.Pr p

abbrev sigma1 [presentation : L.Sigma1Presentation] : 𝚺ᴬ₁.Semisentence 1 :=
  presentation.formula

@[simp] theorem sigma1_eval [L.Sigma1Presentation] (p : V) :
    L.sigma1.val.Evalb ![p] ↔ L.Pr p := Sigma1Presentation.represents p

instance pr_sigma1_definable [L.Sigma1Presentation] : 𝚺ᴬ₁-Predicate L.Pr :=
  (evalb_definable (V := V) L.sigma1).of_iff fun p => (L.sigma1_eval p).symm

noncomputable abbrev effectiveTheory [L.Sigma1Presentation] :=
  OpenTuring.Internal.Tait.effectiveTheory L.sigma1

instance sigma1Presentation (L : IntLogic V) : L.Sigma1Presentation where
  formula := L.D
  represents _ := Iff.rfl

/-- A machine rule system retains the Σ₁ formula used to construct its calculus. -/
noncomputable abbrev _root_.OpenTuring.Internal.ProvRules.sigma1Presentation
    {D : 𝚺ᴬ₁.Semisentence 1} (h : ProvRules D V) : h.intLogic.Sigma1Presentation :=
  inferInstance

end Presentation

section Certified
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
  {Presentation : Type} [ProvabilityPresentation V Presentation] (L : IntLogic V Presentation) [L.Sigma1Presentation]

theorem compiledSentence_iff_of_presentation (p : V) :
    (compiledSentence L.sigma1).val.Evalb ![p] ↔ L.Pr (chiS 0 p) := by
  simp [compiledSentence, Disj.chiS_defined.iff]

private theorem translate_conj {p q : V} (left : IsUFormula ℒₛₑₜ p) (right : IsUFormula ℒₛₑₜ q) :
    chiS 0 (p ^⋏ q) = cand (chiS 0 p) (chiS 0 q) := by
  simp [chiS, tr_and left right, posPair]

omit [L.Sigma1Presentation] in
private theorem and_intro {p q : V} (hp : L.Pr p) (hq : L.Pr q) : L.Pr (cand p q) :=
  (Logic.Ctx.andIntro (S := L.T.toLogic) (Γ := []) (.thm hp) (.thm hq)).empty

private theorem padding_provable (stamp : V) : L.Pr (chiS 0 (qqVerums stamp)) := by
  have top : L.Pr (chiS 0 (^⊤ : V)) := by
    simpa [chiS, tr_verum, posPair, cneg, T, codes] using (L.T.toLogic.identity (1 : V))
  induction stamp using ISigma1.sigma1_succ_induction with
  | zero => simpa using top
  | succ n ih =>
    rw [qqVerums_succ, translate_conj (by simp) (IsSemiformula.qqVerums (n := 0) n).isUFormula]
    exact and_intro L top ih
  | hP => definability

theorem effective_axiom_of_presentation {p : V} (member : p ∈ L.effectiveTheory.Δ₁Class) (offset : V) :
    L.Pr (chiS offset p) := by
  obtain ⟨body, _, stamp, _, rfl, wf, _, closed, accepted⟩ :=
    (Language.paddedAxiom_iff ℒₛₑₜ _ p).mp member
  have padding := (IsSemiformula.qqVerums (n := (0 : V)) stamp).isUFormula (L := ℒₛₑₜ)
  rw [chiS_closed (by simp [wf.isUFormula, padding]) closed offset, translate_conj wf.isUFormula padding]
  exact and_intro L ((L.compiledSentence_iff_of_presentation body).mp
    ((certified_iff _ body).mpr ⟨stamp,accepted⟩)) (L.padding_provable stamp)

theorem effective_refutation_iff_of_presentation : Bootstrapping.Provable L.effectiveTheory (^⊥ : V) ↔ L.Pr 1 := by
  refine ⟨refutation_tr L _ (fun _ ax => L.effective_axiom_of_presentation ax), fun refutation => ?_⟩
  have candidate : L.Pr (chiS 0 (^⊥ : V)) := by
    have h := L.T.mp refutation (L.T.k 1 (L.T.neg 1))
    simpa [chiS, tr_falsum, negPair, cneg, Codes.neg, T, codes] using h
  obtain ⟨stamp,member⟩ := exists_padding (compiledSentence L.sigma1) ℒₛₑₜ
    (p := (^⊥ : V)) (by simp) (by simp) ((L.compiledSentence_iff_of_presentation _).mpr candidate)
  let target := insert (^⊥ : V) (0 : V)
  let axiomCode := (^⊥ : V) ^⋏ qqVerums stamp
  have ctx : IsFormulaSet ℒₛₑₜ target := by
    intro y hy
    rcases mem_bitInsert_iff.mp hy with rfl | hy <;> simp_all
  have tail : IsFormula ℒₛₑₜ (qqVerums stamp) := IsSemiformula.qqVerums stamp
  have well : IsFormula ℒₛₑₜ axiomCode := by simp [axiomCode, tail]
  have take : Derivable L.effectiveTheory (insert axiomCode target) :=
    .by_axm (by simp [well,ctx]) axiomCode (by simp) member
  apply (Derivable.cut axiomCode take ?_).toProvable
  rw [show Bootstrapping.neg ℒₛₑₜ axiomCode = (^⊤ : V) ^⋎ Bootstrapping.neg ℒₛₑₜ (qqVerums stamp) by
    simp [axiomCode,tail.isUFormula]]
  exact Derivable.or_m (p := ^⊤) (q := Bootstrapping.neg ℒₛₑₜ (qqVerums stamp)) (by simp) (.verum (by simp [IsSemiformula.neg_iff.mpr tail,ctx]) (by simp))

/-- An external theorem compiles even when the calculus runs over a nonstandard model. -/
theorem compile_theorem_of_presentation {σ : Sentence ℒₛₑₜ} (proof : L.effectiveTheory ⊢ σ) :
    L.Pr (chiS 0 (⌜σ⌝ : V)) := by
  obtain ⟨d, checked⟩ := internalize_provability (V := V) proof
  have result := derivation_tr L _ (fun _ ax => L.effective_axiom_of_presentation ax) (d+d) checked.2 d
    (by simp) le_rfl le_rfl
  rw [checked.1] at result
  apply L.T.mp result
  apply seqC_elim L
  intro p present
  obtain rfl : p = (⌜σ⌝ : V) := by simpa using present
  rw [chiS_closed (Sentence.quote_isUFormula σ) (Language.shift_sentence ℒₛₑₜ σ) d]
  exact L.T.toLogic.identity _

/-- Over the naturals, a compiled theorem yields a Foundation proof of the original sentence. -/
theorem proves_of_compiled_with_presentation {Presentation : Type} [ProvabilityPresentation Nat Presentation]
    (K : IntLogic Nat Presentation) [K.Sigma1Presentation] {σ : Sentence ℒₛₑₜ}
    (proof : K.Pr (chiS 0 (⌜σ⌝ : Nat))) : K.effectiveTheory ⊢ σ := by
  obtain ⟨stamp,accepted⟩ := (certified_iff _ _).mp ((K.compiledSentence_iff_of_presentation _).mpr proof)
  exact Language.proves_of_certificate ℒₛₑₜ _ σ stamp accepted

end Certified

section Sigma1
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] (L : IntLogic V)

theorem compiledSentence_iff (p : V) :
    (compiledSentence L.D).val.Evalb ![p] ↔ L.Pr (chiS 0 p) :=
  L.compiledSentence_iff_of_presentation p

theorem effective_axiom {p : V} (member : p ∈ (Tait.effectiveTheory L.D).Δ₁Class) (offset : V) :
    L.Pr (chiS offset p) :=
  L.effective_axiom_of_presentation member offset

theorem effective_refutation_iff :
    Bootstrapping.Provable (Tait.effectiveTheory L.D) (^⊥ : V) ↔ L.Pr 1 :=
  L.effective_refutation_iff_of_presentation

theorem compile_theorem {σ : Sentence ℒₛₑₜ} (proof : (Tait.effectiveTheory L.D) ⊢ σ) :
    L.Pr (chiS 0 (⌜σ⌝ : V)) :=
  L.compile_theorem_of_presentation proof

theorem proves_of_compiled (K : IntLogic Nat) {σ : Sentence ℒₛₑₜ}
    (proof : K.Pr (chiS 0 (⌜σ⌝ : Nat))) : (Tait.effectiveTheory K.D) ⊢ σ :=
  K.proves_of_compiled_with_presentation proof

end Sigma1

end IntLogic
end OpenTuring.Internal.Tait
