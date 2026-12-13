module
public import OpenTuring.Arithmetic.Interpretation.Translate
@[expose] public section
/-! # Code equations for the arithmetic translation

Consecutive-variable vectors, well-formedness of graphs and translations, and the
facts that the translation commutes with negation and with the shift of free
variables. -/
namespace OpenTuring.Arithmetic.Interpretation
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {Target : Language} [Target.Encodable] [Target.LORDefinable]

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-! ## Consecutive variables -/

lemma idv_spec : ∀ n : V, IsSemitermVec Target n n (idv (Target := Target) n) ∧ ∀ i < n, (idv (Target := Target) n).[i] = ^#i := by
  intro n
  induction n using ISigma1.pi1_succ_induction
  · definability
  · simp
  · rename_i n ih
    refine ⟨by simpa using ih.1.qVec, ?_⟩
    intro i hi
    rcases zero_or_succ i with rfl | ⟨i, rfl⟩
    · simp [qVec]
    · have hi' : i < n := by simpa using hi
      simp [qVec, ih.1.lh, nth_termBShiftVec ih.1.isUTerm hi', ih.2 i hi']

lemma idv_semitermVec (n : V) : IsSemitermVec Target n n (idv (Target := Target) n) := (idv_spec n).1
@[simp] lemma nth_idv {n i : V} (hi : i < n) : (idv (Target := Target) n).[i] = ^#i := (idv_spec n).2 i hi
@[simp] lemma len_idv (n : V) : len (idv (Target := Target) n) = n := (idv_semitermVec (Target := Target) n).lh

lemma boundVars_semitermVec (d : ℕ) (n : V) :
    IsSemitermVec Target n (n + (d : V)) (boundVars (Target := Target) d n) := by
  induction d with
  | zero => simpa [boundVars] using idv_semitermVec (Target := Target) n
  | succ d ih => simpa [boundVars, Nat.cast_succ, add_assoc] using ih.termBShiftVec

@[simp] lemma nth_boundVars (d : ℕ) {n i : V} (hi : i < n) :
    (boundVars (Target := Target) d n).[i] = ^#(i + (d : V)) := by
  induction d with
  | zero => simpa [boundVars] using nth_idv (Target := Target) hi
  | succ d ih =>
    simp [boundVars, nth_termBShiftVec (boundVars_semitermVec d n).isUTerm hi,
      ih, Nat.cast_succ, add_assoc]

@[simp] lemma len_boundVars (d : ℕ) (n : V) :
    len (boundVars (Target := Target) d n) = n := (boundVars_semitermVec d n).lh

@[simp] lemma boundVars_zero (d : ℕ) : boundVars (Target := Target) d (0 : V) = 0 :=
  (IsSemitermVec.empty_iff (L := Target) (n := 0 + (d : V))).mp (boundVars_semitermVec d 0)

/-! ## Templates -/

lemma semiformula_mono {n m p : V} (h : IsSemiformula Target n p) (hnm : n ≤ m) :
    IsSemiformula Target m p := ⟨h.isUFormula, le_trans h.bv_le hnm⟩

lemma tq_semiformula {k : ℕ} (φ : Semisentence Target k) : IsSemiformula Target (k : V) (tq φ : V) := by
  rw [tq_eq]; simp

@[simp] lemma shift_tq {k : ℕ} (φ : Semisentence Target k) : shift Target (tq φ : V) = (tq φ : V) := by
  rw [tq_eq, Sentence.quote_def, ← Semiformula.quote_shift]
  congr 1
  unfold Rewriting.emb Rewriting.shift
  rw [← TransitiveRewriting.comp_app]; congr 2
  ext x <;> simp

lemma lor_func_cases {k f : V} (h : (ℒₒᵣ).IsFunc k f) :
    (k = 0 ∧ f = zeroIndex) ∨ (k = 0 ∧ f = oneIndex) ∨ (k = 2 ∧ f = addIndex) ∨
      (k = 2 ∧ f = mulIndex) := by
  have e₀ : (⌜(Language.Zero.zero : (ℒₒᵣ).Func 0)⌝ : V) = zeroIndex := rfl
  have e₁ : (⌜(Language.One.one : (ℒₒᵣ).Func 0)⌝ : V) = oneIndex := rfl
  have e₂ : (⌜(Language.Add.add : (ℒₒᵣ).Func 2)⌝ : V) = addIndex := rfl
  have e₃ : (⌜(Language.Mul.mul : (ℒₒᵣ).Func 2)⌝ : V) = mulIndex := rfl
  simpa [isFunc_iff_LOR, e₀, e₁, e₂, e₃] using h

lemma vec2_eq' {v : V} (h : len v = 2) : v.[0] ∷ v.[1] ∷ 0 = v := by
  apply nth_ext' 2 (by simp [one_add_one_eq_two]) h
  intro i hi
  rcases zero_or_succ i with rfl | ⟨i, rfl⟩
  · simp
  · rcases zero_or_succ i with rfl | ⟨i, rfl⟩
    · simp
    · exfalso; have : i + 1 + 1 < 2 := hi; simp [← one_add_one_eq_two] at this

/-! ## Graph equations -/

section
variable (ι : Interp Target)

lemma G_func2 {ε n s t : V} (g : V) (hg : (ℒₒᵣ).IsFunc 2 g) (hs : IsUTerm ℒₒᵣ s)
    (ht : IsUTerm ℒₒᵣ t) :
    G ι ε n (^func 2 g (s ∷ t ∷ (0 : V))) =
      funcG ι ε n 2 g (G ι ε n s ∷ G ι ε n t ∷ (0 : V)) := by
  have hv : IsUTermVec ℒₒᵣ 2 (s ∷ t ∷ (0 : V)) := by simp [hs, ht]
  rw [G, CodedRelational.termGraph, (Graph.construction ι).result_func' hg hv]
  have h2 : (2 : V) = 1 + 1 := one_add_one_eq_two.symm
  have hv1 : IsUTermVec ℒₒᵣ 1 (t ∷ (0 : V)) := by
    simpa using (show IsUTermVec ℒₒᵣ (0 + 1) (t ∷ (0 : V)) from
      (show IsUTermVec ℒₒᵣ 0 (0 : V) by simp).adjoin ht)
  have e : (Graph.construction ι).resultVec ℒₒᵣ ![n, ε] 2 (s ∷ t ∷ (0 : V)) =
      G ι ε n s ∷ G ι ε n t ∷ (0 : V) := by
    rw [h2, (Graph.construction ι).resultVec_cons ℒₒᵣ _ (by simpa using hv1) hs]
    have e1 := (Graph.construction ι).resultVec_cons ℒₒᵣ ![n, ε]
      (show IsUTermVec ℒₒᵣ 0 (0 : V) by simp) ht
    simp only [zero_add] at e1
    rw [e1]; simp [G, CodedRelational.termGraph]
  rw [e]; rfl

lemma G_add {ε n s t : V} (hs : IsUTerm ℒₒᵣ s) (ht : IsUTerm ℒₒᵣ t) :
    G ι ε n (s ^+ t) = binG (Target := Target) (tq ι.add) ε n (G ι ε n s) (G ι ε n t) := by
  unfold qqAdd
  rw [G_func2 ι _ (by simp) hs ht]
  simp [funcG]

lemma G_mul {ε n s t : V} (hs : IsUTerm ℒₒᵣ s) (ht : IsUTerm ℒₒᵣ t) :
    G ι ε n (s ^* t) = binG (Target := Target) (tq ι.mul) ε n (G ι ε n s) (G ι ε n t) := by
  unfold qqMul
  rw [G_func2 ι _ (by simp) hs ht]
  simp [funcG, addIndex_ne_mulIndex.symm]

lemma G_zero (ε n : V) : G ι ε n (𝟎 : V) = un (Target := Target) (tq ι.zero) (bs (Target := Target) ε) ^#0 := by
  rw [qqZero_eq_qqFunc, G, CodedRelational.termGraph, (Graph.construction ι).result_func' (by simp) (by simp)]
  show funcG ι ε n 0 _ _ = _
  simp [funcG]

lemma G_one (ε n : V) : G ι ε n (𝟏 : V) = un (Target := Target) (tq ι.one) (bs (Target := Target) ε) ^#0 := by
  rw [qqOne_eq_qqFunc, G, CodedRelational.termGraph, (Graph.construction ι).result_func' (by simp) (by simp)]
  show funcG ι ε n 0 _ _ = _
  simp [funcG, zeroIndex_ne_oneIndex.symm]

/-- Every ℒₒᵣ term is a variable, a constant, a sum or a product. -/
lemma lor_term_cases {n t : V} (ht : IsSemiterm ℒₒᵣ n t) :
    (∃ z < n, t = ^#z) ∨ (∃ x, t = ^&x) ∨ t = 𝟎 ∨ t = 𝟏 ∨
      (∃ a b, IsSemiterm ℒₒᵣ n a ∧ IsSemiterm ℒₒᵣ n b ∧ t = a ^+ b) ∨
      (∃ a b, IsSemiterm ℒₒᵣ n a ∧ IsSemiterm ℒₒᵣ n b ∧ t = a ^* b) := by
  rcases IsSemiterm.case_iff.mp ht with h | h | ⟨k, f, v, hf, hv, rfl⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · rcases lor_func_cases hf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · right; right; left; rw [qqZero_eq_qqFunc]; simp [show v = 0 by simpa using hv]
    · right; right; right; left; rw [qqOne_eq_qqFunc]; simp [show v = 0 by simpa using hv]
    · right; right; right; right; left
      refine ⟨v.[0], v.[1], hv.nth (by simp), hv.nth (by simp), ?_⟩
      unfold qqAdd; rw [vec2_eq' hv.lh]
    · right; right; right; right; right
      refine ⟨v.[0], v.[1], hv.nth (by simp), hv.nth (by simp), ?_⟩
      unfold qqMul; rw [vec2_eq' hv.lh]

end

lemma zero_lt_three' : (0 : V) < 3 := by
  rw [show (3 : V) = 0 + 1 + 1 + 1 by norm_num]; simp
lemma one_lt_three' : (1 : V) < 3 := by
  rw [show (3 : V) = 1 + 1 + 1 by norm_num]; simp
lemma two_lt_three' : (2 : V) < 3 := by
  rw [show (3 : V) = 2 + 1 by norm_num]; exact lt_add_one 2
lemma zero_lt_two' : (0 : V) < 2 := by simp

lemma lt_add_three {n a : V} (ha : a < 3) : a < n + 1 + 1 + 1 :=
  lt_of_lt_of_le ha (by
    rw [show n + 1 + 1 + 1 = n + 3 by rw [add_assoc, add_assoc]; norm_num]
    exact le_add_of_nonneg_left (by simp))

lemma lt_add_two {n a : V} (ha : a < 2) : a < n + 1 + 1 :=
  lt_of_lt_of_le ha (by
    rw [show n + 1 + 1 = n + 2 by rw [add_assoc, one_add_one_eq_two]]
    exact le_add_of_nonneg_left (by simp))

end OpenTuring.Arithmetic.Interpretation
