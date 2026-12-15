module
public import OpenTuring.FirstOrder.InternalFormulaInterpretation.Sequents
public import OpenTuring.Logic.ProofTransfer.SequentMap

/-! Uniform transport of actual internal derivation codes under a relational
formula interpretation. Source axiom images are supplied as target proofs;
all logical rules, including quantified introduction and cut, are handled by
the existing arithmetic sequent induction. -/
@[expose] public section
namespace OpenTuring.FirstOrder.InternalFormulaInterpretation.Templates

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open OpenTuring.Logic.ProofTransfer

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable {S T : Language} [S.Encodable] [S.LORDefinable] [T.Encodable] [T.LORDefinable]
variable [RelationalLanguage S V]
variable (templates : Templates S T V)

noncomputable def sequentMap : SequentMap S T V where
  formula _ p := templates.formula p
  image _ s := templates.sequent s
  definedImage := by definability
  formulaSet := fun _ {_} h => templates.sequent_formed h
  member := fun _ {_ _} h => templates.member h
  insert_iff _ p s y := by rw [templates.sequent_insert]
  mono := fun _ {_ _} h => templates.sequent_mono h
  shift_iff := fun _ {_} hs _ => by rw [templates.sequent_shift hs]
  truth _ := templates.formula_verum
  negation := fun _ {_} hp => templates.formula_neg hp.isUFormula
  conjunction := fun _ {_ _} hp hq => templates.formula_and hp.isUFormula hq.isUFormula
  disjunction := fun _ {_ _} hp hq => templates.formula_or hp.isUFormula hq.isUFormula

variable {sourceTheory : Theory S} [sourceTheory.Δ₁] {targetTheory : Theory T} [targetTheory.Δ₁]
variable (axioms : ∀ p : V, p ∈ sourceTheory.Δ₁Class → Provable targetTheory (templates.formula p))

include axioms in
theorem introRules : IntroRules templates.sequentMap sourceTheory targetTheory where
  axiom_step _ s p hs hp hA := by
    apply Derivable.wk (templates.sequent_formed hs) ?_ (axioms p hA)
    intro q hq
    simpa only [mem_singleton_iff.mp hq] using templates.member hp
  forall_step _ s p hs hp proof := by
    have valid : IsSemiformula S 1 p := by simpa using IsSemiformula.all.mp (hs _ hp)
    change Derivable targetTheory (templates.sequent (insert (free S p) (setShift S s))) at proof
    rw [templates.sequent_insert,templates.formula_free valid,templates.sequent_shift hs] at proof
    apply Derivable.all_m ?_ proof
    rw [←templates.formula_all valid.isUFormula]
    exact templates.member hp
  exists_step _ s p t hs hp ht proof := by
    have valid : IsSemiformula S 1 p := by simpa using IsSemiformula.exs.mp (hs _ hp)
    change Derivable targetTheory (templates.sequent (insert (substs1 S t p) s)) at proof
    rw [templates.sequent_insert,templates.formula_substs1 valid ht] at proof
    apply Derivable.ex_m ?_ (RelationalCodeInclusion.term ht) proof
    rw [←templates.formula_exs valid.isUFormula]
    exact templates.member hp

include axioms in
theorem derivation {d : V} (proof : Derivation sourceTheory d) :
    Derivable targetTheory (templates.sequent (fstIdx d)) :=
  templates.sequentMap.derivation (templates.introRules axioms) proof d (le_refl d)

include axioms in
theorem provable {p : V} (proof : Provable sourceTheory p) :
    Provable targetTheory (templates.formula p) := by
  obtain ⟨d,hd⟩ := proof
  have target := templates.derivation axioms hd.2
  change Derivable targetTheory {templates.formula p}
  simpa only [hd.1,templates.sequent_singleton] using target

include axioms in
theorem refutation (proof : Provable sourceTheory (^⊥ : V)) :
    Provable targetTheory (^⊥ : V) := by
  simpa only [templates.formula_falsum] using templates.provable axioms proof

end OpenTuring.FirstOrder.InternalFormulaInterpretation.Templates
