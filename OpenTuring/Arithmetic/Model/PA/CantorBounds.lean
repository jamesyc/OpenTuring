module
public import OpenTuring.Arithmetic.Model.PA.CantorDynamics
public import OpenTuring.Arithmetic.Model.PA.OrderedCarrier
public import Mathlib.Tactic.NormNum

/-! Bounds for Cantor coding on the ordered view of a PA model. Every argument
is a model element; no finiteness or standardness assumption occurs. The
coordinates use exactly the existing `pairC`, `fstC`, and `sndC` operations. -/
@[expose] public section
namespace OpenTuring.Arithmetic.Model.OrderedCarrier.Cantor
open _root_.FirstOrder _root_.FirstOrder.Language
variable {A : Type*} [L_arith.Structure A] [Fact (A ⊨ PA)]

noncomputable def triangle (n : OrderedCarrier A) : OrderedCarrier A := ⟨triA A n.raw⟩
noncomputable def pair (x y : OrderedCarrier A) : OrderedCarrier A := ⟨pairC A x.raw y.raw⟩
noncomputable def left (n : OrderedCarrier A) : OrderedCarrier A := ⟨fstC A n.raw⟩
noncomputable def right (n : OrderedCarrier A) : OrderedCarrier A := ⟨sndC A n.raw⟩

theorem pair_eq (x y : OrderedCarrier A) : pair x y = triangle (x+y)+y := by
  apply eq_of_raw_eq
  change addA A (triA A (addA A y.raw x.raw)) y.raw = _
  rw [pa_add_comm model y.raw x.raw]
  rfl

@[simp] theorem triangle_zero : triangle (0 : OrderedCarrier A) = 0 :=
  eq_of_raw_eq (pa_tri_zero model)

theorem twice_triangle (n : OrderedCarrier A) : 2 * triangle n = n * (n+1) := by
  apply eq_of_raw_eq
  change mulA A (ofNatA A 2) (triA A n.raw) = mulA A n.raw (n+1).raw
  rw [raw_succ]
  exact pa_mul_two_tri model n.raw

theorem triangle_succ (n : OrderedCarrier A) : triangle (n+1) = triangle n+n+1 := by
  apply eq_of_raw_eq
  change triA A (n+1).raw = (triangle n+n+1).raw
  rw [raw_succ,raw_succ,pa_tri_succ model]
  exact (basicLaws_of_model model).add_succ _ _

theorem triangle_mono {x y : OrderedCarrier A} (h : x ≤ y) : triangle x ≤ triangle y :=
  pa_tri_mono model h

theorem le_triangle (n : OrderedCarrier A) : n ≤ triangle n := by
  exact pa_le_tri model n.raw

@[simp] theorem left_pair (x y : OrderedCarrier A) : left (pair x y) = x :=
  eq_of_raw_eq (pa_fstC_pairC model x.raw y.raw)
@[simp] theorem right_pair (x y : OrderedCarrier A) : right (pair x y) = y :=
  eq_of_raw_eq (pa_sndC_pairC model x.raw y.raw)
@[simp] theorem pair_coordinates (n : OrderedCarrier A) : pair (left n) (right n) = n :=
  eq_of_raw_eq (pa_pairC_unpairC model n.raw)

theorem pair_mono {a b c d : OrderedCarrier A} (ha : a ≤ c) (hb : b ≤ d) :
    pair a b ≤ pair c d := by
  rw [pair_eq,pair_eq]
  exact add_le_add (triangle_mono (add_le_add ha hb)) hb

theorem pair_strict_right (a b : OrderedCarrier A) : pair a b < pair a (b+1) := by
  have bound := triangle_mono (show a+b ≤ a+(b+1) by simp only [←add_assoc]; exact le_self_add)
  rw [pair_eq,pair_eq]
  exact add_lt_add_of_le_of_lt bound (lt_add_of_pos_right b zero_lt_one)

theorem twice_right_le (a b : OrderedCarrier A) : 2*b ≤ pair a b := by
  have bound := le_triangle (a+b)
  rw [pair_eq]
  rw [two_mul]
  exact add_le_add (le_trans le_add_self bound) (le_refl b)

theorem twice_unpairRight_le (n : OrderedCarrier A) : 2*right n ≤ n := by
  simpa only [pair_coordinates] using twice_right_le (left n) (right n)

theorem right_minimum (n : OrderedCarrier A) : pair 0 (right n) ≤ n := by
  simpa only [pair_coordinates] using pair_mono (zero_le : 0 ≤ left n) (le_refl (right n))

theorem right_le_of_le_pair_zero {n k : OrderedCarrier A} (h : n ≤ pair 0 k) :
    right n ≤ k := by
  by_contra failure
  have step := (add_one_le_iff k (right n)).mpr (lt_of_not_ge failure)
  have increasing := pair_mono (le_refl (0 : OrderedCarrier A)) step
  have minimal := right_minimum n
  have strict := pair_strict_right 0 k
  exact (not_lt_of_ge (le_trans minimal h)) (lt_of_lt_of_le strict increasing)

theorem diagonal_band (a b j : OrderedCarrier A) (bound : j ≤ b) :
    left (pair (a+b) 0+j) = a+b-j ∧ right (pair (a+b) 0+j) = j := by
  have sum : a+b-j+j = a+b := tsub_add_cancel_of_le (le_trans bound le_add_self)
  have eq : pair (a+b-j) j = pair (a+b) 0+j := by
    simp only [pair_eq,sum,add_zero]
  rw [←eq,left_pair,right_pair]
  exact ⟨rfl,rfl⟩

theorem triangle_add (a b : OrderedCarrier A) :
    triangle (a+b) = triangle a+triangle b+a*b := by
  apply mul_left_cancel₀ (by norm_num : (2 : OrderedCarrier A) ≠ 0)
  calc
    2*triangle (a+b) = (a+b)*(a+b+1) := twice_triangle (a+b)
    _ = a*(a+1)+b*(b+1)+2*(a*b) := by ring
    _ = 2*triangle a+2*triangle b+2*(a*b) := by rw [twice_triangle,twice_triangle]
    _ = 2*(triangle a+triangle b+a*b) := by ring

theorem pair_zero_double_gt {d : OrderedCarrier A} (positive : 0 < d) :
    2*pair d 0 < pair 0 (2*d) := by
  have h := triangle_add d d
  simp only [pair_eq,add_zero,zero_add]
  rw [show 2*d = d+d by ring,h]
  calc
    2*triangle d = triangle d+triangle d := two_mul _
    _ ≤ triangle d+triangle d+d*d := le_self_add
    _ < triangle d+triangle d+d*d+(d+d) :=
      lt_add_of_pos_right _ (lt_of_lt_of_le positive le_self_add)

theorem triangle_ge_three_mul {n : OrderedCarrier A} (large : 5 ≤ n) :
    3*n ≤ triangle n := by
  apply le_of_mul_le_mul_left (a := (2 : OrderedCarrier A)) _ (by norm_num)
  calc
    2*(3*n) = n*(5+1) := by ring
    _ ≤ n*(n+1) := mul_le_mul_of_nonneg_left (add_le_add large (le_refl 1)) zero_le
    _ = 2*triangle n := (twice_triangle n).symm

theorem pair_zero_succ_ge_four_mul {b : OrderedCarrier A} (large : 5 ≤ b) :
    4*b ≤ pair 0 (b+1) := by
  have bound := triangle_ge_three_mul large
  simp only [pair_eq,zero_add,triangle_succ]
  calc
    4*b = 3*b+b := by ring
    _ ≤ triangle b+b := add_le_add bound (le_refl b)
    _ ≤ triangle b+b+(b+1+1) := le_self_add
    _ = triangle b+b+1+(b+1) := by ring

theorem pair_zero_three : pair (0 : OrderedCarrier A) 3 = 9 := by
  have eq : triangle (3 : OrderedCarrier A) = 6 := by
    apply mul_left_cancel₀ (by norm_num : (2 : OrderedCarrier A) ≠ 0)
    rw [twice_triangle]
    norm_num
  rw [pair_eq,zero_add]
  rw [eq]
  norm_num

/-- Twice decoding a code near a diagonal start stays within the inner code. -/
theorem double_tail_bound {k x : OrderedCarrier A} (large : 3 ≤ k)
    (bound : x ≤ 2*pair (k+3+pair 0 k) 0) :
    right (right x) ≤ pair 0 k := by
  let b := pair 0 k
  let d := k+3+b
  have b_large : 9 ≤ b := by
    have h := pair_mono (le_refl (0 : OrderedCarrier A)) large
    simpa only [pair_zero_three] using h
  have k_bound : 2*k ≤ b := twice_right_le 0 k
  have d_bound : d ≤ 2*b := by
    calc
      d = k+3+b := rfl
      _ ≤ k+k+b := add_le_add (add_le_add (le_refl k) large) (le_refl b)
      _ = 2*k+b := by ring
      _ ≤ b+b := add_le_add k_bound (le_refl b)
      _ = 2*b := (two_mul b).symm
  by_contra failure
  have tail_bound : b+1 ≤ right (right x) :=
    (add_one_le_iff b _).mpr (lt_of_not_ge failure)
  have first := right_minimum (right x)
  have mono := pair_mono (le_refl (0 : OrderedCarrier A)) tail_bound
  have four := pair_zero_succ_ge_four_mul (le_trans (by norm_num : (5 : OrderedCarrier A) ≤ 9) b_large)
  have second_bound : 2*d ≤ right x := by
    calc
      2*d ≤ 2*(2*b) := mul_le_mul_of_nonneg_left d_bound zero_le
      _ = 4*b := by ring
      _ ≤ pair 0 (b+1) := four
      _ ≤ pair 0 (right (right x)) := mono
      _ ≤ right x := first
  have second := right_minimum x
  have mono' := pair_mono (le_refl (0 : OrderedCarrier A)) second_bound
  have strict := pair_zero_double_gt (show 0 < d from
    lt_of_lt_of_le (by norm_num : (0 : OrderedCarrier A) < 3)
      (le_trans le_add_self le_self_add))
  change x ≤ 2*pair d 0 at bound
  exact (not_lt_of_ge bound) (lt_of_lt_of_le strict (le_trans mono' second))

end OpenTuring.Arithmetic.Model.OrderedCarrier.Cantor
