module
public import OpenTuring.Arithmetic.Interpretation.WellFormed
@[expose] public section
/-! # The arithmetic translation commutes with negation and shift -/
namespace OpenTuring.Arithmetic.Interpretation
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {Target : Language} [Target.Encodable] [Target.LORDefinable]

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (ι : Interp Target)

/-! ## Negation -/

theorem J_neg : ∀ n p : V, IsSemiformula ℒₒᵣ n p → ∀ ε, IsSemiterm Target n ε →
    J ι ε n (neg ℒₒᵣ p) = neg Target (J ι ε n p) := by
  intro n p hp
  revert n p
  apply IsSemiformula.induction1 𝚷 (P := fun n p => ∀ ε, IsSemiterm Target n ε →
    J ι ε n (neg ℒₒᵣ p) = neg Target (J ι ε n p))
  · definability
  · intro n k r v hr hv ε he
    simp [hr, hv.isUTerm]
  · intro n k r v hr hv ε he
    have := rel_two_lor hr; subst this
    have ha := (atomJ_semiformula ι (R := r) he (hv.nth zero_lt_two') (hv.nth one_lt_two)).isUFormula
    simp [hr, hv.isUTerm, ha]
  · intro n ε _; simp
  · intro n ε _; simp
  · intro n p q hp hq ihp ihq ε he
    simp [hp.isUFormula, hq.isUFormula, hp.isUFormula.neg, hq.isUFormula.neg, ihp ε he, ihq ε he,
      (J_semiformula ι n p hp ε he).isUFormula, (J_semiformula ι n q hq ε he).isUFormula]
  · intro n p q hp hq ihp ihq ε he
    simp [hp.isUFormula, hq.isUFormula, hp.isUFormula.neg, hq.isUFormula.neg, ihp ε he, ihq ε he,
      (J_semiformula ι n p hp ε he).isUFormula, (J_semiformula ι n q hq ε he).isUFormula]
  · intro n p hp ih ε he
    have hd := (un_semiformula (V := V) ι.dom (bs_semiterm he) (a := ^#0) (by simp)).isUFormula
    simp [hp.isUFormula, hp.isUFormula.neg, ih _ (bs_semiterm he), hd,
      (J_semiformula ι _ p hp _ (bs_semiterm he)).isUFormula]
  · intro n p hp ih ε he
    have hd := (un_semiformula (V := V) ι.dom (bs_semiterm he) (a := ^#0) (by simp)).isUFormula
    simp [hp.isUFormula, hp.isUFormula.neg, ih _ (bs_semiterm he), hd,
      (J_semiformula ι _ p hp _ (bs_semiterm he)).isUFormula]

/-! ## Shift -/

lemma termShiftVec_of_bvars {k w : V} (hw : IsUTermVec Target k w)
    (h : ∀ i < k, ∃ z, w.[i] = ^#z) : termShiftVec Target k w = w := by
  apply nth_ext' k (by simp [hw]) hw.lh.symm
  intro i hi
  obtain ⟨z, hz⟩ := h i hi
  rw [nth_termShiftVec hw hi, hz]; simp

lemma bvars_cons {k z w : V} (h : ∀ i < k, ∃ z, w.[i] = ^#z) :
    ∀ i < k + 1, ∃ z', (^#z ∷ w).[i] = ^#z' := by
  intro i hi
  rcases zero_or_succ i with rfl | ⟨i, rfl⟩
  · exact ⟨z, by simp⟩
  · simpa using h i (by simpa using hi)

lemma boundVars_bvars (d : ℕ) (n : V) :
    ∀ i < n, ∃ z, (boundVars (Target := Target) d n).[i] = ^#z :=
  fun _ hi => ⟨_, nth_boundVars d hi⟩

lemma shift_subst_bvars {k m w p : V} (hp : IsSemiformula Target k p) (hw : IsSemitermVec Target k m w)
    (h : ∀ i < k, ∃ z, w.[i] = ^#z) :
    shift Target (subst Target w p) = subst Target w (shift Target p) := by
  rw [shift_substs hp hw, termShiftVec_of_bvars hw.isUTerm h]

lemma termShiftVec_cons_bvars {k t w : V} (ht : IsUTerm Target t) (hw : IsUTermVec Target k w)
    (h : ∀ i < k, ∃ z, w.[i] = ^#z) :
    termShiftVec Target (k + 1) (t ∷ w) = termShift Target t ∷ w := by
  rw [termShiftVec_cons ht hw, termShiftVec_of_bvars hw h]

lemma shift_bs {n ε : V} (he : IsSemiterm Target n ε) :
    termShift Target (bs (Target := Target) ε) = bs (Target := Target) (termShift Target ε) := (termBShift_termShift he).symm

lemma bs_shift_semiterm {n ε : V} (he : IsSemiterm Target n ε) :
    IsSemiterm Target n (termShift Target ε) := he.termShift

lemma shift_binG (φ : Semisentence Target 4) {ε n a b : V} (he : IsSemiterm Target n ε)
    (ha : IsSemiformula Target (n + 1) a) (hb : IsSemiformula Target (n + 1) b) :
    shift Target (binG (Target := Target) (tq φ) ε n a b) =
      binG (Target := Target) (tq φ) (termShift Target ε) n (shift Target a) (shift Target b) := by
  have h4 : IsSemiformula Target 4 (tq φ : V) := by simpa using tq_semiformula (V := V) φ
  have hv := boundVars_semitermVec (Target := Target) 3 n
  have e : n + 1 + 1 + 1 = n + 3 := by rw [add_assoc, add_assoc]; norm_num
  have l : IsSemitermVec Target (n + 1) (n + 1 + 1 + 1) (^#1 ∷ boundVars (Target := Target) 3 n) :=
    vec_bvar_cons (lt_add_three one_lt_three') (by rw [e]; exact hv)
  have r : IsSemitermVec Target (n + 1) (n + 1 + 1 + 1) (^#0 ∷ boundVars (Target := Target) 3 n) :=
    vec_bvar_cons (lt_add_three zero_lt_three') (by rw [e]; exact hv)
  have he3 := bs_semiterm (bs_semiterm (bs_semiterm he))
  have o₃ : IsSemitermVec Target 3 (n + 1 + 1 + 1) (^#1 ∷ ^#0 ∷ ^#2 ∷ (0 : V)) := by
    rw [show (3 : V) = 0 + 1 + 1 + 1 by norm_num]
    exact vec_bvar_cons (lt_add_three one_lt_three') (vec_bvar_cons (lt_add_three zero_lt_three')
      (vec_bvar_cons (lt_add_three two_lt_three') (by simp)))
  have o : IsSemitermVec Target 4 (n + 1 + 1 + 1) (bs (Target := Target) (bs (Target := Target) (bs (Target := Target) ε)) ∷ ^#1 ∷ ^#0 ∷ ^#2 ∷ (0 : V)) := by
    rw [show (4 : V) = 3 + 1 by norm_num]
    exact IsSemitermVec.cons_iff.mpr ⟨he3, o₃⟩
  have bl := bvars_cons (z := 1) (boundVars_bvars (Target := Target) 3 n)
  have br := bvars_cons (z := 0) (boundVars_bvars (Target := Target) 3 n)
  have bo : ∀ i < 3, ∃ z, (^#1 ∷ ^#0 ∷ ^#2 ∷ (0 : V)).[i] = ^#z := by
    rw [show (3 : V) = 0 + 1 + 1 + 1 by norm_num]
    exact bvars_cons (bvars_cons (bvars_cons (fun i hi => by simp at hi)))
  have hsa := (ha.subst l).isUFormula
  have hsb := (hb.subst r).isUFormula
  have hso := (h4.subst o).isUFormula
  simp only [binG]
  rw [shift_exs (by simp [hsa, hsb, hso]), shift_exs (by simp [hsa, hsb, hso]),
    shift_and (by simp [hsa, hsb]) hso, shift_and hsa hsb, shift_subst_bvars ha l bl,
    shift_subst_bvars hb r br, shift_substs h4 o, shift_tq,
    show (4 : V) = 3 + 1 by norm_num, termShiftVec_cons_bvars he3.isUTerm o₃.isUTerm bo,
    shift_bs (bs_semiterm (bs_semiterm he)), shift_bs (bs_semiterm he), shift_bs he]

lemma shift_eqAt {m ε a b : V} (he : IsSemiterm Target m ε) (ha : IsSemiterm Target m a)
    (hb : IsSemiterm Target m b) :
    shift Target (CodedRelational.eqAt ι.eq ε a b) =
      CodedRelational.eqAt ι.eq (termShift Target ε) (termShift Target a) (termShift Target b) := by
  have h3 : IsSemiformula Target 3 (tq ι.eq : V) := by simpa using tq_semiformula (V := V) ι.eq
  have hw : IsSemitermVec Target 3 m (ε ∷ a ∷ b ∷ (0 : V)) := by
    rw [show (3 : V) = 0 + 1 + 1 + 1 by norm_num]; simp [he, ha, hb]
  have hw2 : IsUTermVec Target 2 (a ∷ b ∷ (0 : V)) := by simp [ha.isUTerm, hb.isUTerm]
  unfold CodedRelational.eqAt
  rw [shift_substs h3 hw, shift_tq, show (3 : V) = 2 + 1 by norm_num,
    termShiftVec_cons he.isUTerm hw2, termShiftVec_cons₂ ha.isUTerm hb.isUTerm]

lemma shift_un (φ : Semisentence Target 2) {m ε a : V} (he : IsSemiterm Target m ε)
    (ha : IsSemiterm Target m a) :
    shift Target (un (Target := Target) (tq φ) ε a) = un (Target := Target) (tq φ) (termShift Target ε) (termShift Target a) := by
  have h2 : IsSemiformula Target 2 (tq φ : V) := by simpa using tq_semiformula (V := V) φ
  have hw : IsSemitermVec Target 2 m (ε ∷ a ∷ (0 : V)) := by
    rw [show (2 : V) = 0 + 1 + 1 by simp [one_add_one_eq_two]]; simp [he, ha]
  unfold un
  rw [shift_substs h2 hw, shift_tq, termShiftVec_cons₂ he.isUTerm ha.isUTerm]

lemma termShift_add {a b : V} (ha : IsUTerm ℒₒᵣ a) (hb : IsUTerm ℒₒᵣ b) :
    termShift ℒₒᵣ (a ^+ b) = termShift ℒₒᵣ a ^+ termShift ℒₒᵣ b := by
  unfold qqAdd
  rw [termShift_func (by simp) (by simp [ha, hb]), termShiftVec_cons₂ ha hb]

lemma termShift_mul {a b : V} (ha : IsUTerm ℒₒᵣ a) (hb : IsUTerm ℒₒᵣ b) :
    termShift ℒₒᵣ (a ^* b) = termShift ℒₒᵣ a ^* termShift ℒₒᵣ b := by
  unfold qqMul
  rw [termShift_func (by simp) (by simp [ha, hb]), termShiftVec_cons₂ ha hb]

lemma termShift_zero : termShift ℒₒᵣ (𝟎 : V) = 𝟎 := by
  rw [qqZero_eq_qqFunc, termShift_func (by simp) (by simp)]; simp

lemma termShift_one : termShift ℒₒᵣ (𝟏 : V) = 𝟏 := by
  rw [qqOne_eq_qqFunc, termShift_func (by simp) (by simp)]; simp

lemma shift_G {ε n : V} (he : IsSemiterm Target n ε) : ∀ t, IsSemiterm ℒₒᵣ n t →
    shift Target (G ι ε n t) = G ι (termShift Target ε) n (termShift ℒₒᵣ t) := by
  refine IsSemiterm.induction 𝚷
    (P := fun t => shift Target (G ι ε n t) = G ι (termShift Target ε) n (termShift ℒₒᵣ t)) ?_ ?_ ?_ ?_
  · definability
  · intro z hz
    simp [shift_eqAt ι (m := n + 1) (a := ^#0) (b := ^#(z + 1)) (bs_semiterm he) (by simp)
      (by simp [hz]), shift_bs he]
  · intro x
    simp [shift_eqAt ι (m := n + 1) (a := ^#0) (b := ^&x) (bs_semiterm he) (by simp) (by simp),
      shift_bs he]
  · intro k f v hf hv ih
    rcases lor_func_cases hf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have : v = 0 := by simpa using hv
      subst this
      rw [show (^func (0 : V) (zeroIndex : V) 0 : V) = 𝟎 by rw [qqZero_eq_qqFunc], G_zero,
        termShift_zero, G_zero, shift_un ι.zero (bs_semiterm he) (show IsSemiterm Target (n + 1) ^#0
          by simp), shift_bs he]
      simp
    · have : v = 0 := by simpa using hv
      subst this
      rw [show (^func (0 : V) (oneIndex : V) 0 : V) = 𝟏 by rw [qqOne_eq_qqFunc], G_one,
        termShift_one, G_one, shift_un ι.one (bs_semiterm he) (show IsSemiterm Target (n + 1) ^#0
          by simp), shift_bs he]
      simp
    · have h0 := hv.nth zero_lt_two'
      have h1 := hv.nth one_lt_two
      rw [← vec2_eq' hv.lh, show (^func (2 : V) (addIndex : V) (v.[0] ∷ v.[1] ∷ 0) : V) =
        v.[0] ^+ v.[1] by rfl, G_add ι h0.isUTerm h1.isUTerm, termShift_add h0.isUTerm h1.isUTerm,
        G_add ι h0.isUTerm.termShift h1.isUTerm.termShift,
        shift_binG ι.add he (G_semiformula ι he _ h0) (G_semiformula ι he _ h1),
        ih 0 zero_lt_two', ih 1 one_lt_two]
    · have h0 := hv.nth zero_lt_two'
      have h1 := hv.nth one_lt_two
      rw [← vec2_eq' hv.lh, show (^func (2 : V) (mulIndex : V) (v.[0] ∷ v.[1] ∷ 0) : V) =
        v.[0] ^* v.[1] by rfl, G_mul ι h0.isUTerm h1.isUTerm, termShift_mul h0.isUTerm h1.isUTerm,
        G_mul ι h0.isUTerm.termShift h1.isUTerm.termShift,
        shift_binG ι.mul he (G_semiformula ι he _ h0) (G_semiformula ι he _ h1),
        ih 0 zero_lt_two', ih 1 one_lt_two]

lemma shift_relT (R : V) : shift Target (relT ι R) = relT ι R := by
  unfold relT; split <;> simp

lemma shift_atomJ {ε n R t₀ t₁ : V} (he : IsSemiterm Target n ε) (h₀ : IsSemiterm ℒₒᵣ n t₀)
    (h₁ : IsSemiterm ℒₒᵣ n t₁) :
    shift Target (atomJ ι ε n R t₀ t₁) =
      atomJ ι (termShift Target ε) n R (termShift ℒₒᵣ t₀) (termShift ℒₒᵣ t₁) := by
  have hv := boundVars_semitermVec (Target := Target) 2 n
  have e : n + 1 + 1 = n + 2 := by rw [add_assoc, one_add_one_eq_two]
  have l : IsSemitermVec Target (n + 1) (n + 1 + 1) (^#1 ∷ boundVars (Target := Target) 2 n) :=
    vec_bvar_cons (lt_add_two one_lt_two) (by rw [e]; exact hv)
  have r : IsSemitermVec Target (n + 1) (n + 1 + 1) (^#0 ∷ boundVars (Target := Target) 2 n) :=
    vec_bvar_cons (lt_add_two zero_lt_two') (by rw [e]; exact hv)
  have he2 := bs_semiterm (bs_semiterm he)
  have o₂ : IsSemitermVec Target 2 (n + 1 + 1) (^#1 ∷ ^#0 ∷ (0 : V)) := by
    rw [show (2 : V) = 0 + 1 + 1 by simp [one_add_one_eq_two]]
    exact vec_bvar_cons (lt_add_two one_lt_two) (vec_bvar_cons (lt_add_two zero_lt_two') (by simp))
  have o : IsSemitermVec Target 3 (n + 1 + 1) (bs (Target := Target) (bs (Target := Target) ε) ∷ ^#1 ∷ ^#0 ∷ (0 : V)) := by
    rw [show (3 : V) = 2 + 1 by norm_num]
    exact IsSemitermVec.cons_iff.mpr ⟨he2, o₂⟩
  have bl := bvars_cons (z := 1) (boundVars_bvars (Target := Target) 2 n)
  have br := bvars_cons (z := 0) (boundVars_bvars (Target := Target) 2 n)
  have bo : ∀ i < 2, ∃ z, (^#1 ∷ ^#0 ∷ (0 : V)).[i] = ^#z := by
    rw [show (2 : V) = 0 + 1 + 1 by simp [one_add_one_eq_two]]
    exact bvars_cons (bvars_cons (fun i hi => by simp at hi))
  have hR : IsSemiformula Target 3 (relT ι R) := relT_semiformula ι R le_rfl
  have g₀ := G_semiformula ι he t₀ h₀
  have g₁ := G_semiformula ι he t₁ h₁
  have hsa := (g₀.subst l).isUFormula
  have hsb := (g₁.subst r).isUFormula
  have hso := (hR.subst o).isUFormula
  simp only [atomJ]
  rw [shift_exs (by simp [hsa, hsb, hso]), shift_exs (by simp [hsa, hsb, hso]),
    shift_and (by simp [hsa, hsb]) hso, shift_and hsa hsb, shift_subst_bvars g₀ l bl,
    shift_subst_bvars g₁ r br, shift_substs hR o, shift_relT,
    show (3 : V) = 2 + 1 by norm_num, termShiftVec_cons_bvars he2.isUTerm o₂.isUTerm bo,
    shift_bs (bs_semiterm he), shift_bs he, shift_G ι he t₀ h₀, shift_G ι he t₁ h₁]

theorem J_shift : ∀ n p : V, IsSemiformula ℒₒᵣ n p → ∀ ε, IsSemiterm Target n ε →
    J ι (termShift Target ε) n (shift ℒₒᵣ p) = shift Target (J ι ε n p) := by
  intro n p hp
  revert n p
  apply IsSemiformula.induction1 𝚷 (P := fun n p => ∀ ε, IsSemiterm Target n ε →
    J ι (termShift Target ε) n (shift ℒₒᵣ p) = shift Target (J ι ε n p))
  · definability
  · intro n k r v hr hv ε he
    have := rel_two_lor hr; subst this
    have h0 := hv.nth zero_lt_two'
    have h1 := hv.nth one_lt_two
    rw [shift_rel hr hv.isUTerm, J_rel hr hv.isUTerm.termShiftVec, J_rel hr hv.isUTerm,
      shift_atomJ ι he h0 h1, nth_termShiftVec hv.isUTerm zero_lt_two',
      nth_termShiftVec hv.isUTerm one_lt_two]
  · intro n k r v hr hv ε he
    have := rel_two_lor hr; subst this
    have h0 := hv.nth zero_lt_two'
    have h1 := hv.nth one_lt_two
    rw [shift_nrel hr hv.isUTerm, J_nrel hr hv.isUTerm.termShiftVec, J_nrel hr hv.isUTerm,
      shift_neg (atomJ_semiformula ι he h0 h1), shift_atomJ ι he h0 h1,
      nth_termShiftVec hv.isUTerm zero_lt_two', nth_termShiftVec hv.isUTerm one_lt_two]
  · intro n ε _; simp
  · intro n ε _; simp
  · intro n p q hp hq ihp ihq ε he
    rw [shift_and hp.isUFormula hq.isUFormula, J_and hp.isUFormula.shift hq.isUFormula.shift,
      J_and hp.isUFormula hq.isUFormula, ihp ε he, ihq ε he,
      shift_and (J_semiformula ι n p hp ε he).isUFormula (J_semiformula ι n q hq ε he).isUFormula]
  · intro n p q hp hq ihp ihq ε he
    rw [shift_or hp.isUFormula hq.isUFormula, J_or hp.isUFormula.shift hq.isUFormula.shift,
      J_or hp.isUFormula hq.isUFormula, ihp ε he, ihq ε he,
      shift_or (J_semiformula ι n p hp ε he).isUFormula (J_semiformula ι n q hq ε he).isUFormula]
  · intro n p hp ih ε he
    have hd := un_semiformula (V := V) ι.dom (bs_semiterm he) (a := ^#0) (by simp)
    have hj := J_semiformula ι _ p hp _ (bs_semiterm he)
    rw [shift_all hp.isUFormula, J_all hp.isUFormula.shift, J_all hp.isUFormula, ← shift_bs he,
      ih _ (bs_semiterm he), shift_all (by simp [hd.isUFormula, hj.isUFormula]),
      shift_or (by simp [hd.isUFormula]) hj.isUFormula, shift_neg hd,
      shift_un ι.dom (bs_semiterm he) (show IsSemiterm Target (n + 1) ^#0 by simp)]
    simp
  · intro n p hp ih ε he
    have hd := un_semiformula (V := V) ι.dom (bs_semiterm he) (a := ^#0) (by simp)
    have hj := J_semiformula ι _ p hp _ (bs_semiterm he)
    rw [shift_exs hp.isUFormula, J_exs hp.isUFormula.shift, J_exs hp.isUFormula, ← shift_bs he,
      ih _ (bs_semiterm he), shift_exs (by simp [hd.isUFormula, hj.isUFormula]),
      shift_and hd.isUFormula hj.isUFormula,
      shift_un ι.dom (bs_semiterm he) (show IsSemiterm Target (n + 1) ^#0 by simp)]
    simp

end OpenTuring.Arithmetic.Interpretation
