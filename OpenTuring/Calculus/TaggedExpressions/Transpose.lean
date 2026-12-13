module
public import OpenTuring.Calculus.TaggedExpressions.Arithmetic
public import OpenTuring.Calculus.SevenHead.Internal.Codes
public import OpenTuring.Arithmetic.SequenceIteration

/-! Translate the public sequent compiler's constructor codes into the
transposed Cantor layout. Both the graph and the recursion equations hold
in the nonstandard arithmetic models used by proof search. -/
public section
namespace OpenTuring.Calculus.TaggedExpressions.Transpose
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open OpenTuring.Internal OpenTuring.ArithmeticSequence OpenTuring.Search.CounterExpressions
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

theorem sum_le_cantor (a b : V) : a + b ≤ cantor a b := by
  have diagonal (n : V) : n ≤ cantor n 0 := by
    by_cases zero : n = 0
    · simp [zero]
    · obtain ⟨m, hm⟩ := eq_succ_of_pos (pos_iff_ne_zero.mpr zero)
      rw [hm, cantor_wrap]
      have below : m ≤ cantor 0 m := by rw [cantor_factor, zero_add]; simp
      simpa only [add_comm] using add_le_add_right below (1 : V)
  rw [cantor_factor]
  exact (diagonal (a + b)).trans (le_add_of_nonneg_right (by simp))

private theorem child_bounds {n : V} (nonzero : n ≠ 0) :
    cantorLeft (n / 4) < n ∧ cantorRight (n / 4) < n := by
  have short : n / 4 < n := div_lt_of_pos_of_one_lt (pos_iff_ne_zero.mpr nonzero) (by norm_num)
  have total : cantorLeft (n / 4) + cantorRight (n / 4) ≤ n / 4 := by
    have decoded : cantor (cantorLeft (n / 4)) (cantorRight (n / 4)) = n / 4 := cantor_encode_decode _
    simpa only [decoded] using sum_le_cantor (cantorLeft (n / 4)) (cantorRight (n / 4))
  exact ⟨lt_of_le_of_lt ((le_add_of_nonneg_right (by simp)).trans total) short,
    lt_of_le_of_lt ((le_add_of_nonneg_left (by simp)).trans total) short⟩

/-- Translate one original code, using already translated subformulas.
The constructor tag and variable labels are preserved. The two fields
of each Cantor-coded constructor use the literal compiler's order. -/
@[expose] noncomputable def convert (n : V) (prior : V → V) : V :=
  if n = 0 then 0 else
    let fields := n / 4
    let a := cantorLeft fields
    let b := cantorRight fields
    let tag := n - 4 * fields
    if tag = 0 then modelTag 4 0 (prior a) (prior b)
    else if tag = 1 then modelTag 4 1 a b
    else if tag = 2 then modelTag 4 2 b (prior a)
    else modelTag 4 3 a b

private theorem convert_congr {n : V} {a b : V → V} (agrees : ∀ i < n, a i = b i) : convert n a = convert n b := by
  by_cases zero : n = 0
  · simp [convert, zero]
  · obtain ⟨left, right⟩ := child_bounds zero
    simp only [convert, ite_eq_right zero, agrees _ left, agrees _ right]

private noncomputable def bookStep (n history : V) : V := convert n (znth history)

private def bookStepDef : 𝚺ᴬ₁.Semisentence 3 :=
  .mkSigma “out n history.
    (n = 0 ∧ out = 0) ∨ (n ≠ 0 ∧ ∃ q a b tag,
      !divDef q n 4 ∧ !cantorLeftDef a q ∧ !cantorRightDef b q ∧ !subDef tag n (4 * q) ∧
      ((tag = 0 ∧ ∃ u v, !znthDef u history a ∧ !znthDef v history b ∧ !(tagDef 4 0) out u v) ∨
       (tag = 1 ∧ !(tagDef 4 1) out a b) ∨
       (tag = 2 ∧ ∃ v, !znthDef v history a ∧ !(tagDef 4 2) out b v) ∨
       (tag ≠ 0 ∧ tag ≠ 1 ∧ tag ≠ 2 ∧ !(tagDef 4 3) out a b)))”

omit [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] in
private theorem operator_add (v : Fin 2 → V) :
    (Semiterm.Operator.Add.add (L := ℒₒᵣ)).val v = v 0 + v 1 := by
  rw [Matrix.fun_eq_vec_two v]
  simp

private theorem numeral_operator (v : Fin 0 → V) (n : Nat) :
    (Semiterm.Operator.numeral ℒₒᵣ n).val v = (n : V) := by
  rw [show v = (![] : Fin 0 → V) from Subsingleton.elim _ _,
    Tarski.Structure.numeral_eq_numeral, numeral_eq_natCast]

omit [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] in
private theorem operator_mul (v : Fin 2 → V) :
    (Semiterm.Operator.Mul.mul (L := ℒₒᵣ)).val v = v 0 * v 1 := by
  rw [Matrix.fun_eq_vec_two v]
  simp

private theorem book_step_eval (out n history : V) : bookStepDef.val.Evalb ![out, n, history] ↔ out = bookStep n history := by
  have readTag (tag : Nat) (x a b : V) : (tagDef 4 tag).val.Eval (x :> a :> fun _ : Fin 1 => b) Empty.elim ↔
      x = modelTag 4 tag a b := by
    simpa only [Matrix.vec_single_eq_const] using tagDef_eval 4 tag x a b
  have left (a q : V) : cantorLeftDef.val.Eval (a :> fun _ : Fin 1 => q) Empty.elim ↔ a = cantorLeft q := by
    simpa only [Matrix.vec_single_eq_const] using cantorLeft_eval a q
  have right (b q : V) : cantorRightDef.val.Eval (b :> fun _ : Fin 1 => q) Empty.elim ↔ b = cantorRight q := by
    simpa only [Matrix.vec_single_eq_const] using cantorRight_eval b q
  let t := n - 4 * (n / 4)
  simp [bookStepDef, div_defined.iff, sub_defined.iff, left, right, readTag, znth_defined.iff,
    numeral_operator, operator_mul, Matrix.comp_vecCons', Function.comp_def]
  by_cases n0 : n = 0
  · simp [bookStep, convert, n0]
  · have zeroTest : t = 0 ↔ n ≤ 4 * (n / 4) := by simp [t]
    by_cases t0 : t = 0
    · have ordered := zeroTest.mp t0
      by_cases t1 : t = 1 <;> by_cases t2 : t = 2 <;>
        simp [bookStep, convert, t, n0, t0, ordered, not_lt_of_ge ordered]
    · have positive := lt_of_not_ge (fun ordered => t0 (zeroTest.mpr ordered))
      by_cases t1 : t = 1 <;> by_cases t2 : t = 2 <;>
        simp [bookStep, convert, t, n0, t0, t1, t2, positive, not_le_of_gt positive]

private theorem book_step_defined : 𝚺ᴬ₁-Function₂[V] (bookStep : V → V → V) := by
  have read : 𝚺ᴬ₁-Function₂[V] (bookStep : V → V → V) via bookStepDef := .mk fun v => by
    rw [Matrix.fun_eq_vec_three v]
    exact book_step_eval _ _ _
  exact read.to_definable

private def CodeBook (size history : V) : Prop :=
  Seq history ∧ lh history = size ∧ ∀ i < size, znth history i = bookStep i history

private theorem book_exists (n : V) : ∃ history, CodeBook n history := by
  induction n using ISigma1.sigma1_succ_induction with
  | zero => exact ⟨∅, seq_empty, lh_empty, fun i earlier => (not_lt_zero earlier).elim⟩
  | succ n ih =>
    obtain ⟨old, seq, length, values⟩ := ih
    let entry := bookStep n old
    let extended := old ⁀' entry
    have earlier (i : V) (before : i < n) : znth extended i = znth old i :=
      znth_append_old seq entry (length.symm ▸ before)
    have transfer (i : V) (before : i ≤ n) : bookStep i old = bookStep i extended :=
      convert_congr (fun j small => (earlier j (lt_of_lt_of_le small before)).symm)
    refine ⟨extended, seq.seqCons _, by rw [seq.lh_seqCons, length], fun i below => ?_⟩
    rcases eq_or_lt_of_le (lt_succ_iff_le.mp below) with same | prior
    · subst i
      have stored : znth extended n = entry := by simpa only [extended, length] using znth_append_last seq entry
      exact stored.trans (transfer n le_rfl)
    · exact (earlier i prior).trans ((values i prior).trans (transfer i (le_of_lt prior)))
  | hP =>
    have step := book_step_defined (V := V)
    unfold CodeBook
    definability

private theorem books_agree {a b lenA lenB : V} (first : CodeBook lenA a) (second : CodeBook lenB b) :
    ∀ i < lenA, i < lenB → znth a i = znth b i := by
  have formula : 𝚺ᴬ₁-Predicate[V] (fun i => i < lenA → i < lenB → znth a i = znth b i) := by definability
  exact InductionOnHierarchy.order_induction 𝚺 1 formula fun i ih ha hb =>
    (first.2.2 i ha).trans ((convert_congr (fun j small => ih j small (small.trans ha) (small.trans hb))).trans
      (second.2.2 i hb).symm)

noncomputable def recode (n : V) : V := znth (Classical.choose (book_exists (n + 1))) n

def recodeDef : 𝚺ᴬ₁.Semisentence 2 :=
  .mkSigma “out n. ∃ history size, :Seq history ∧ !lhDef size history ∧ size = n + 1 ∧
    (∀ i < size, ∃ value, !znthDef value history i ∧ !bookStepDef value i history) ∧ !znthDef out history n”

theorem recode_eval (out n : V) : recodeDef.val.Evalb ![out,n] ↔ out = recode n := by
  have read (out n history : V) : bookStepDef.val.Eval (out :> n :> fun _ : Fin 1 => history) Empty.elim ↔
      out = bookStep n history := by
    simpa only [Matrix.vec_single_eq_const] using book_step_eval out n history
  have meaning : recodeDef.val.Evalb ![out, n] ↔ ∃ history, CodeBook (n + 1) history ∧ out = znth history n := by
    simp [recodeDef, CodeBook, lh_defined.iff, znth_defined.iff, read, numeral_operator, operator_add,
      Matrix.comp_vecCons', Function.comp_def]
    constructor
    · rintro ⟨history, seq, length, steps, result⟩
      exact ⟨history, ⟨seq, length, fun i hi => steps i (length.symm ▸ hi)⟩, result⟩
    · rintro ⟨history, ⟨seq, length, steps⟩, result⟩
      exact ⟨history, seq, length, fun i hi => steps i (length ▸ hi), result⟩
  rw [meaning]
  let h := Classical.choose (book_exists (n + 1))
  have verified : CodeBook (n + 1) h := Classical.choose_spec (book_exists (n + 1))
  constructor
  · rintro ⟨history, found, result⟩
    exact result.trans (books_agree found verified n (by simp) (by simp))
  · intro value
    exact ⟨h, verified, value⟩

theorem recode_definable : 𝚺ᴬ₁-Function₁[V] (recode : V → V) := by
  have defined : 𝚺ᴬ₁-Function₁[V] (recode : V → V) via recodeDef := .mk fun v => by
    rw [Matrix.fun_eq_vec_two v]
    exact recode_eval _ _
  exact defined.to_definable

theorem recode_eq (n : V) : recode n = convert n recode := by
  let book := Classical.choose (book_exists (n + 1))
  have verified : CodeBook (n + 1) book := Classical.choose_spec (book_exists (n + 1))
  refine (verified.2.2 n (by simp)).trans (convert_congr fun i earlier => ?_)
  have first : CodeBook (i + 1) (Classical.choose (book_exists (i + 1))) := Classical.choose_spec (book_exists (i + 1))
  exact books_agree verified first i (earlier.trans (by simp)) (by simp)

@[simp] theorem recode_zero : recode (0 : V) = 0 := by rw [recode_eq]; simp [convert]

private theorem unpack_tag (tag : Nat) (small : tag < 4) (a b : V) :
    (4 * cantor a b + (tag : V)) / 4 = cantor a b := by
  have fits : (tag : V) < 4 := by exact_mod_cast small
  rw [add_comm, div_add_mul_self' _ _ (by norm_num : (0 : V) < 4), div_eq_zero_of_lt _ fits, zero_add]

private theorem recode_tag (tag : Nat) (small : tag < 4) (a b : V)
    (nonzero : 4 * cantor a b + (tag : V) ≠ 0) :
    recode (4 * cantor a b + (tag : V)) =
      if tag = 0 then modelTag 4 0 (recode a) (recode b)
      else if tag = 1 then modelTag 4 1 a b
      else if tag = 2 then modelTag 4 2 b (recode a)
      else modelTag 4 3 a b := by
  have low : (4 * cantor a b + (tag : V)) - 4 * cantor a b = (tag : V) := by
    rw [add_comm, Arithmetic.add_sub_self]
  have is0 : ((tag : V) = 0) ↔ tag = 0 := by
    simpa only [Nat.cast_zero] using (nat_cast_inj : (tag : V) = ((0 : Nat) : V) ↔ tag = 0)
  have is1 : ((tag : V) = 1) ↔ tag = 1 := by
    simpa only [Nat.cast_one] using (nat_cast_inj : (tag : V) = ((1 : Nat) : V) ↔ tag = 1)
  have is2 : ((tag : V) = 2) ↔ tag = 2 := by
    simpa only [Nat.cast_ofNat] using (nat_cast_inj : (tag : V) = ((2 : Nat) : V) ↔ tag = 2)
  rw [recode_eq (4 * cantor a b + (tag : V))]
  simp only [convert, ite_eq_right nonzero, unpack_tag tag small, cantorLeft_pair, cantorRight_pair, low, is0, is1, is2]

@[simp] theorem recode_imp (a b : V) : recode (imp a b) = modelTag 4 0 (recode a) (recode b) := by
  have unfoldImp : imp a b = 4 * cantor a b + (0 : V) := by simp [imp]
  by_cases zero : 4 * cantor a b + (0 : V) = 0
  · have product : 4 * cantor a b = 0 := by simpa only [add_zero] using zero
    have code : cantor a b = 0 := (mul_eq_zero.mp product).resolve_left (by norm_num)
    have ab : a + b = 0 := le_antisymm (code ▸ sum_le_cantor a b) (by simp)
    obtain ⟨a0, b0⟩ := add_eq_zero.mp ab
    simp [imp, a0, b0, modelTag, cantor_zero]
  · have exactZero : 4 * cantor a b + ((0 : Nat) : V) ≠ 0 := by simpa using zero
    simpa [unfoldImp] using recode_tag 0 (by decide) a b exactZero

@[simp] theorem recode_mem (a b : V) : recode (mem a b) = modelTag 4 1 a b := by
  simpa [mem] using recode_tag 1 (by decide) a b (by simp)

@[simp] theorem recode_all (x p : V) : recode (all x p) = modelTag 4 2 x (recode p) := by
  simpa [all] using recode_tag 2 (by decide) p x (by simp)

@[simp] theorem recode_equal (a b : V) : recode (eqc a b) = modelTag 4 3 a b := by
  simpa [eqc] using recode_tag 3 (by decide) a b (by simp)

@[simp] theorem recode_false : recode (1 : V) = 1 := by
  simpa [mem, modelTag] using recode_mem (0 : V) 0

end OpenTuring.Calculus.TaggedExpressions.Transpose
