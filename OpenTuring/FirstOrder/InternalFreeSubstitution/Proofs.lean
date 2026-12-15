module
public import OpenTuring.FirstOrder.InternalFreeSubstitution.Sequents
public import OpenTuring.FirstOrder.InternalProof.HeightRules

/-! # Height-preserving substitution in actual internal derivations

The theorem transforms every existing proof constructor. The universal rule
uses the lifted eigenparameter environment, and a shift node is absorbed by
the environment. Both proof height and the cut-complexity bound are preserved.
All induction is over arithmetically definable predicates in the PA model.
-/
@[expose] public section
namespace OpenTuring.FirstOrder.InternalFreeSubstitution
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open OpenTuring.FirstOrder.InternalProof

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable {L : Language} [L.Encodable] [L.LORDefinable]

theorem height_substitution {bound height d values offset : V}
    (proof : HasHeight (∅ : Theory L) (CutAllowed L bound) height d)
    (environment : IsTermVec L (len values) values) :
    DerivableAt (∅ : Theory L) bound height (sequent L values offset (fstIdx d)) := by
  let := cutAllowed_defined (V := V) (L := L)
  have allowedDefined : ℒₒᵣ-predicate (CutAllowed L bound) := by definability
  let := hasHeight_defined (T := (∅ : Theory L)) allowedDefined
  let := derivableAt_defined (T := (∅ : Theory L)) bound
  have predicate : ℒₒᵣ-predicate (fun height : V => ∀ d values offset,
      HasHeight (∅ : Theory L) (CutAllowed L bound) height d →
      IsTermVec L (len values) values →
      DerivableAt (∅ : Theory L) bound height (sequent L values offset (fstIdx d))) := by
    definability
  apply OpenTuring.ArithmeticModel.order_induction predicate ?_ height d values offset proof environment
  intro height ih d values offset proof environment
  have permitted := proof.allowed
  rcases proof.rule with ⟨valid,
    (⟨s,p,rfl,hp,hn⟩ | ⟨s,rfl,hp⟩ | ⟨s,p,q,dp,dq,rfl,hp,hdp,hdq⟩ |
    ⟨s,p,q,d,rfl,hp,hd⟩ | ⟨s,p,d,rfl,hp,hd⟩ | ⟨s,p,t,d,rfl,hp,ht,hd⟩ |
    ⟨s,d,rfl,sub,hd⟩ | ⟨s,d,rfl,eq,hd⟩ | ⟨s,p,d₁,d₂,rfl,h₁,h₂⟩ |
    ⟨s,p,rfl,hp,mem⟩)⟩
  · simp only [fstIdx_axL] at valid ⊢
    apply DerivableAt.em (sequent_valid environment offset valid) (formula_mem_sequent hp)
    rw [← formula_neg environment offset (valid p hp).isUFormula]
    exact formula_mem_sequent hn
  · simp only [fstIdx_verumIntro] at valid ⊢
    apply DerivableAt.verum (sequent_valid environment offset valid)
    simpa only [formula_verum] using (formula_mem_sequent (L := L) (values := values) (offset := offset) hp)
  · simp only [fstIdx_andIntro] at valid ⊢
    obtain ⟨hl,smallLeft,leftProof⟩ := hdp.2
    obtain ⟨hr,smallRight,rightProof⟩ := hdq.2
    have parts := IsSemiformula.and.mp (valid _ hp)
    apply DerivableAt.conjunction (sequent_valid environment offset valid)
      (p := formula L values offset p) (q := formula L values offset q)
    · simpa only [formula_and _ _ parts.1.isUFormula parts.2.isUFormula] using
        (formula_mem_sequent (L := L) (values := values) (offset := offset) hp)
    · simpa only [hdp.1,sequent_insert] using ih hl smallLeft dp values offset leftProof environment
    · simpa only [hdq.1,sequent_insert] using ih hr smallRight dq values offset rightProof environment
    · exact smallLeft
    · exact smallRight
  · simp only [fstIdx_orIntro] at valid ⊢
    obtain ⟨hc,small,childProof⟩ := hd.2
    have parts := IsSemiformula.or.mp (valid _ hp)
    apply DerivableAt.disjunction (sequent_valid environment offset valid)
      (p := formula L values offset p) (q := formula L values offset q)
    · simpa only [formula_or _ _ parts.1.isUFormula parts.2.isUFormula] using
        (formula_mem_sequent (L := L) (values := values) (offset := offset) hp)
    · simpa only [hd.1,sequent_insert] using ih hc small d values offset childProof environment
    · exact small
  · simp only [fstIdx_allIntro] at valid ⊢
    obtain ⟨hc,small,childProof⟩ := hd.2
    have matrix : IsSemiformula L 1 p := by simpa using valid _ hp
    have lifted : IsTermVec L (len (^&0 ∷ termShiftVec L (len values) values))
        (^&0 ∷ termShiftVec L (len values) values) := by
      simp [len_termShiftVec environment.isUTerm,environment.termShiftVec]
    apply DerivableAt.universal (sequent_valid environment offset valid)
      (p := formula L values offset p)
    · simpa only [formula_all _ _ matrix.isUFormula] using
        (formula_mem_sequent (L := L) (values := values) (offset := offset) hp)
    · simpa only [hd.1,sequent_insert,formula_free environment offset matrix,
        sequent_lift environment offset valid] using
        ih hc small d (^&0 ∷ termShiftVec L (len values) values) (offset+1) childProof lifted
    · exact small
  · simp only [fstIdx_exsIntro] at valid ⊢
    obtain ⟨hc,small,childProof⟩ := hd.2
    have matrix : IsSemiformula L 1 p := by simpa using valid _ hp
    apply DerivableAt.existential (sequent_valid environment offset valid)
      (p := formula L values offset p) (t := term L values offset t)
    · simpa only [formula_exs _ _ matrix.isUFormula] using
        (formula_mem_sequent (L := L) (values := values) (offset := offset) hp)
    · exact term_valid environment offset ht
    · simpa only [hd.1,sequent_insert,formula_substs1 environment offset matrix ht] using
        ih hc small d values offset childProof environment
    · exact small
  · simp only [fstIdx_wkRule] at valid ⊢
    obtain ⟨hc,small,childProof⟩ := hd
    exact DerivableAt.weakening (sequent_valid environment offset valid)
      (sequent_mono values offset sub) (ih hc small d values offset childProof environment) small
  · simp only [fstIdx_shiftRule] at valid ⊢
    obtain ⟨hc,small,childProof⟩ := hd
    have childValid := childProof.derivation.case.1
    rw [eq]
    rcases nil_or_adjoin values with rfl | ⟨head,tail,rfl⟩
    · rw [sequent_of_shift_nil offset childValid]
      exact (ih hc small d 0 (offset+1) childProof (by simp)).mono_height (le_of_lt small)
    · have tailValid : IsTermVec L (len tail) tail :=
        (show IsTerm L head ∧ IsTermVec L (len tail) tail from by simpa using environment).2
      rw [sequent_of_shift_cons head tail offset childValid]
      exact (ih hc small d tail offset childProof tailValid).mono_height (le_of_lt small)
  · simp only [fstIdx_cutRule] at valid ⊢
    obtain ⟨hl,smallLeft,leftProof⟩ := h₁.2
    obtain ⟨hr,smallRight,rightProof⟩ := h₂.2
    have matrix : IsFormula L p := by
      have formed : IsFormulaSet L (insert p s) := by
        simpa only [h₁.1] using leftProof.derivation.case.1
      exact formed p (by simp)
    apply DerivableAt.cut (sequent_valid environment offset valid) (p := formula L values offset p)
    · rw [formula_complexity environment offset matrix.isUFormula]
      exact (CutAllowed.cut _ _ _ _ _).mp permitted
    · simpa only [h₁.1,sequent_insert] using ih hl smallLeft d₁ values offset leftProof environment
    · simpa only [h₂.1,sequent_insert,formula_neg environment offset matrix.isUFormula] using
        ih hr smallRight d₂ values offset rightProof environment
    · exact smallLeft
    · exact smallRight
  · have impossible : False := by
      change V ⊧/![p] (⊥ : Semisentence ℒₒᵣ 1) at mem
      simpa using mem
    exact impossible.elim

theorem derivableAt_substitution {bound height s values offset : V}
    (proof : DerivableAt (∅ : Theory L) bound height s)
    (environment : IsTermVec L (len values) values) :
    DerivableAt (∅ : Theory L) bound height (sequent L values offset s) := by
  obtain ⟨d,rfl,proof⟩ := proof
  exact height_substitution proof environment

/-- The eigenparameter shift does not increase the internal proof height. -/
theorem derivableAt_shift {bound height s : V}
    (proof : DerivableAt (∅ : Theory L) bound height s) :
    DerivableAt (∅ : Theory L) bound height (setShift L s) := by
  simpa only [sequent_shift proof.valid] using
    (derivableAt_substitution (values := 0) (offset := 1) proof (by simp))

end OpenTuring.FirstOrder.InternalFreeSubstitution
