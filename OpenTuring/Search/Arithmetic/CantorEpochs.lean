module
public import OpenTuring.Arithmetic.Model.PA.CantorBounds
public import OpenTuring.Arithmetic.Model.PA.OrderedInduction
public import OpenTuring.Arithmetic.Model.IndexedIteration

/-! Exact Cantor epoch synchronization in arbitrary PA models. A bounded
arithmetically definable cursor suffices; beta-coded execution histories are
instances. All indices, lengths, and bounds are elements of the model. -/
@[expose] public section
namespace OpenTuring.Search.Arithmetic.CantorEpochs
open _root_.FirstOrder _root_.FirstOrder.Language
open OpenTuring.FirstOrder OpenTuring.Arithmetic.Model
open OrderedCarrier OrderedCarrier.Cantor
variable {A : Type*} [L_arith.Structure A] [Fact (A ⊨ PA)]

structure Residual (remainder : OrderedCarrier A → OrderedCarrier A) : Prop where
  bounded : ∀ n, remainder n ≤ right (right n)
  exhausted : ∀ n, right (right n)+2 ≤ left n → remainder n = 0

namespace Residual
variable {remainder cursor : OrderedCarrier A → OrderedCarrier A}
    (residual : Residual remainder)
    (defined : DefinableFun1 A (fun x => (cursor ⟨x⟩).raw))
    {length : OrderedCarrier A}
    (initial : cursor 0 = 2)
    (next : ∀ i, i < length → cursor (i+1) = i+3+remainder (cursor i))

include residual defined initial next in
/-- The coarse bound does not assert monotonicity of the cursor. -/
theorem cursor_bounds (i : OrderedCarrier A) (hi : i ≤ length) :
    i+2 ≤ cursor i ∧ cursor i ≤ 2*(i+2) := by
  have dplus : DefinableFun1 A (fun x => addA A x (ofNatA A 2)) :=
    definable_add.app₂ (.proj 0) (.const (ofNatA A 2))
  have dp : Definable1 A (fun x => (⟨x⟩ : OrderedCarrier A) ≤ length →
      (⟨x⟩ : OrderedCarrier A)+2 ≤ cursor ⟨x⟩ ∧
      cursor ⟨x⟩ ≤ 2*((⟨x⟩ : OrderedCarrier A)+2)) :=
    (FiniteDefinable.app₂ definable_le (.proj 0) (.const length.raw)).imp
      ((FiniteDefinable.app₂ definable_le dplus defined).and
        (FiniteDefinable.app₂ definable_le defined
          (definable_mul.app₂ (.const (ofNatA A 2)) dplus)))
  refine definableInduction
    (P := fun x => x ≤ length → x+2 ≤ cursor x ∧ cursor x ≤ 2*(x+2)) dp ?_ ?_ i hi
  · intro _
    rw [initial,zero_add]
    norm_num
  · intro j ih limit
    have old := ih (le_trans le_self_add limit)
    have transition := next j ((add_one_le_iff j length).mp limit)
    have small : remainder (cursor j) ≤ right (cursor j) := by
      have twice := twice_unpairRight_le (right (cursor j))
      exact le_trans (residual.bounded _) (le_trans
        (by rw [two_mul]; exact le_self_add) twice)
    have tail : remainder (cursor j) ≤ j+2 := by
      apply le_of_mul_le_mul_left (a := (2 : OrderedCarrier A)) _ (by norm_num)
      exact le_trans (mul_le_mul_of_nonneg_left small zero_le)
        (le_trans (twice_unpairRight_le (cursor j)) old.2)
    have successor : j+1+2 = j+3 := by ring
    rw [successor,transition]
    refine ⟨le_self_add,?_⟩
    calc
      j+3+remainder (cursor j) ≤ j+3+(j+2) := add_le_add (le_refl _) tail
      _ ≤ j+3+(j+3) := add_le_add (le_refl _)
        (add_le_add (le_refl j) (by norm_num : (2 : OrderedCarrier A) ≤ 3))
      _ = 2*(j+3) := (two_mul _).symm

include residual in
theorem exhausted_band {k j : OrderedCarrier A} (bound : j ≤ pair 0 k) :
    remainder (pair (k+3+pair 0 k) 0+j) = 0 := by
  apply residual.exhausted
  have coordinates := diagonal_band (k+3) (pair 0 k) j bound
  rw [coordinates.1,coordinates.2]
  have inner := right_le_of_le_pair_zero bound
  have sum : j+(k+3+pair 0 k-j) = k+3+pair 0 k :=
    add_sub_of_le (le_trans bound le_add_self)
  apply le_of_add_le_add_left (a := j)
  rw [sum]
  calc
    j+(right j+2) ≤ pair 0 k+(k+2) := add_le_add bound
      (add_le_add inner (le_refl 2))
    _ ≤ pair 0 k+(k+3) := add_le_add (le_refl _)
      (add_le_add (le_refl k) (by norm_num : (2 : OrderedCarrier A) ≤ 3))
    _ = k+3+pair 0 k := add_comm _ _

include residual defined initial next in
/-- Exact synchronization at an arbitrary model-valued command prefix.
The trace need only satisfy its recurrence below the supplied bound. -/
theorem synchronize {k : OrderedCarrier A} (large : 3 ≤ k)
    (long : pair (k+3) (pair 0 k) ≤ length) :
    cursor (pair (k+3) (pair 0 k)-2) = pair (k+3) (pair 0 k) := by
  let b := pair 0 k
  let m := pair (k+3+b) 0
  have b_large : 9 ≤ b := by
    have bound := pair_mono (le_refl (0 : OrderedCarrier A)) large
    simpa only [pair_zero_three] using bound
  have code : pair (k+3) b = m+b := by
    dsimp only [m]
    simp only [pair_eq,add_zero]
  have m_large : 3 ≤ m := by
    have lower := le_triangle (k+3+b)
    change 3 ≤ pair (k+3+b) 0
    rw [pair_eq,add_zero,add_zero]
    exact le_trans (le_trans le_add_self le_self_add) lower
  obtain ⟨r,hr⟩ := exists_add_of_le m_large
  have m_eq : m = r+3 := by simpa only [add_comm] using hr
  have span : m+b ≤ length := by rwa [code] at long
  have m_span : m ≤ length := le_trans le_self_add span
  have r_plus (a : OrderedCarrier A) (ha : a ≤ 3) : r+a ≤ m := by
    rw [m_eq]
    exact add_le_add (le_refl r) ha
  have r_span : r ≤ length := le_trans (le_trans le_self_add (r_plus 0 (by norm_num))) m_span
  have old := (residual.cursor_bounds defined initial next r r_span).2
  have double : cursor r ≤ 2*m := le_trans old
    (mul_le_mul_of_nonneg_left (r_plus 2 (by norm_num)) zero_le)
  have tail : remainder (cursor r) ≤ b := le_trans (residual.bounded _)
    (double_tail_bound large double)
  have first_step : cursor (r+1) = m+remainder (cursor r) := by
    rw [next r ((add_one_le_iff r length).mp
      (le_trans (r_plus 1 (by norm_num)) m_span)),m_eq]
  have in_band : m ≤ cursor (r+1) ∧ cursor (r+1) ≤ m+b := by
    rw [first_step]
    exact ⟨le_self_add,add_le_add (le_refl m) tail⟩
  have band_zero (x : OrderedCarrier A) (lower : m ≤ x) (upper : x ≤ m+b) :
      remainder x = 0 := by
    have sum := add_sub_of_le lower
    have offset : x-m ≤ b := by
      apply le_of_add_le_add_left (a := m)
      rw [sum]
      exact upper
    have done := residual.exhausted_band (k := k) offset
    change remainder (m+(x-m)) = 0 at done
    rwa [sum] at done
  have first : cursor (r+2) = m+1 := by
    have transition := next (r+1) ((add_one_le_iff (r+1) length).mp (by
      have bound := le_trans (r_plus 2 (by norm_num)) m_span
      simpa only [add_assoc,show (1 : OrderedCarrier A)+1 = 2 by norm_num] using bound))
    rw [show r+2 = (r+1)+1 by ring,transition,band_zero _ in_band.1 in_band.2,add_zero,m_eq]
    ring
  have dindex : DefinableFun1 A (fun x => addA A (addA A r.raw x) (ofNatA A 2)) :=
    definable_add.app₂ (definable_add.app₂ (.const r.raw) (.proj 0)) (.const (ofNatA A 2))
  have dvalue : DefinableFun1 A (fun x => addA A (addA A m.raw x) (ofNatA A 1)) :=
    definable_add.app₂ (definable_add.app₂ (.const m.raw) (.proj 0)) (.const (ofNatA A 1))
  have dp : Definable1 A (fun x => (⟨x⟩ : OrderedCarrier A)+1 ≤ b →
      cursor (r+⟨x⟩+2) = m+⟨x⟩+1) := by
    have raw : Definable1 A (fun x => leA A (addA A x (ofNatA A 1)) b.raw →
        (cursor (r+⟨x⟩+2)).raw = (m+⟨x⟩+1).raw) :=
      (FiniteDefinable.app₂ definable_le
        (definable_add.app₂ (.proj 0) (.const (ofNatA A 1))) (.const b.raw)).imp
        ((defined.comp dindex).eq dvalue)
    apply Definable1.equiv _ raw
    intro x
    exact imp_congr_right (fun _ => ⟨congrArg OrderedCarrier.raw,eq_of_raw_eq⟩)
  have traverse : ∀ j : OrderedCarrier A, j+1 ≤ b → cursor (r+j+2) = m+j+1 := by
    apply definableInduction (P := fun j => j+1 ≤ b → cursor (r+j+2) = m+j+1) dp
    · intro _
      simpa only [add_zero] using first
    · intro j ih limit
      have prev_limit : j+1 ≤ b := le_trans le_self_add limit
      have previous := ih prev_limit
      have done := band_zero (m+j+1)
        (by rw [add_assoc]; exact le_self_add)
        (by rw [add_assoc]; exact add_le_add (le_refl m) prev_limit)
      have step_bound : (r+j+2)+1 ≤ length := by
        calc
          (r+j+2)+1 = m+j := by rw [m_eq]; ring
          _ ≤ m+b := add_le_add (le_refl m) (le_trans le_self_add prev_limit)
          _ ≤ length := span
      rw [show r+(j+1)+2 = (r+j+2)+1 by ring,
        next _ ((add_one_le_iff _ _).mp step_bound),previous,done,add_zero,m_eq]
      ring
  have b_one : 1 ≤ b := le_trans (by norm_num : (1 : OrderedCarrier A) ≤ 9) b_large
  have last_offset : b-1+1 = b := tsub_add_cancel_of_le b_one
  have finish := traverse (b-1) (by rw [last_offset])
  have two_code : 2 ≤ m+b := le_trans
    (le_trans (by norm_num : (2 : OrderedCarrier A) ≤ 3) m_large) le_self_add
  have index : r+(b-1)+2 = m+b-2 := by
    apply add_right_cancel (b := (2 : OrderedCarrier A))
    calc
      r+(b-1)+2+2 = (r+3)+(b-1+1) := by ring
      _ = m+b := by rw [←m_eq,last_offset]
      _ = m+b-2+2 := (tsub_add_cancel_of_le two_code).symm
  have value : m+(b-1)+1 = m+b := by rw [add_assoc,last_offset]
  rw [index,value] at finish
  change cursor (pair (k+3) b-2) = pair (k+3) b
  rwa [code]

end Residual

omit [Fact (A ⊨ PA)] in
/-- Raw-carrier interface for any arithmetically definable bounded cursor. -/
theorem synchronize (hPA : A ⊨ PA) {remainder cursor : A → A}
    (defined : DefinableFun1 A cursor)
    (bounded : ∀ n, leA A (remainder n) (sndC A (sndC A n)))
    (exhausted : ∀ n, leA A (addA A (sndC A (sndC A n)) (ofNatA A 2)) (fstC A n) →
      remainder n = zeroA A)
    (length k : A) (initial : cursor (zeroA A) = ofNatA A 2)
    (next : ∀ i, ltA A i length → cursor (succA A i) =
      addA A (addA A i (ofNatA A 3)) (remainder (cursor i)))
    (large : leA A (ofNatA A 3) k)
    (long : leA A (pairC A (addA A k (ofNatA A 3)) (pairC A (zeroA A) k)) length) :
    cursor (subA A (pairC A (addA A k (ofNatA A 3)) (pairC A (zeroA A) k)) (ofNatA A 2)) =
      pairC A (addA A k (ofNatA A 3)) (pairC A (zeroA A) k) := by
  let : Fact (A ⊨ PA) := ⟨hPA⟩
  let lifted : OrderedCarrier A → OrderedCarrier A := fun n => ⟨remainder n.raw⟩
  let viewed : OrderedCarrier A → OrderedCarrier A := fun n => ⟨cursor n.raw⟩
  have residual : Residual lifted :=
    ⟨fun n => bounded n.raw,fun n h => eq_of_raw_eq (exhausted n.raw h)⟩
  have first : viewed 0 = 2 := eq_of_raw_eq initial
  have tick (i : OrderedCarrier A) (limit : i < (⟨length⟩ : OrderedCarrier A)) :
      viewed (i+1) = i+3+lifted (viewed i) := by
    apply eq_of_raw_eq
    change cursor (i+1).raw = _
    rw [raw_succ]
    exact next i.raw limit
  exact congrArg OrderedCarrier.raw
    (residual.synchronize defined first tick (k := ⟨k⟩) large long)

omit [Fact (A ⊨ PA)] in
/-- Raw-model adapter for a beta-coded cursor history. No external iteration
or natural-number restriction on the synchronization index is used. -/
theorem synchronize_beta (hPA : A ⊨ PA) {remainder : A → A}
    (bounded : ∀ n, leA A (remainder n) (sndC A (sndC A n)))
    (exhausted : ∀ n, leA A (addA A (sndC A (sndC A n)) (ofNatA A 2)) (fstC A n) →
      remainder n = zeroA A)
    (a b length k : A)
    (initial : betaA A a b (zeroA A) = ofNatA A 2)
    (next : ∀ i, ltA A i length → betaA A a b (succA A i) =
      addA A (addA A i (ofNatA A 3)) (remainder (betaA A a b i)))
    (large : leA A (ofNatA A 3) k)
    (long : leA A (pairC A (addA A k (ofNatA A 3)) (pairC A (zeroA A) k)) length) :
    betaA A a b
      (subA A (pairC A (addA A k (ofNatA A 3)) (pairC A (zeroA A) k)) (ofNatA A 2)) =
      pairC A (addA A k (ofNatA A 3)) (pairC A (zeroA A) k) :=
  synchronize hPA (DefinableFun1.beta hPA a b) bounded exhausted length k initial next large long

omit [Fact (A ⊨ PA)] in
/-- Every arithmetically definable residual has a cursor history of every
model-valued length. The witnesses come from a projected beta iteration. -/
theorem cursor_exists (hPA : A ⊨ PA) {remainder : A → A}
    (defined : DefinableFun1 A remainder) (length : A) :
    ∃ cursor : A → A, DefinableFun1 A cursor ∧ cursor (zeroA A) = ofNatA A 2 ∧
      ∀ i, ltA A i length → cursor (succA A i) =
        addA A (addA A i (ofNatA A 3)) (remainder (cursor i)) := by
  have transition : DefinableFun2 A (fun i w =>
      addA A (addA A i (ofNatA A 3)) (remainder w)) :=
    definable_add.app₂ (definable_add.app₂ (.proj 0) (.const (ofNatA A 3)))
      (FiniteDefinableFunction.comp defined (.proj 1))
  exact IndexedIteration.exists_sequence hPA transition length (ofNatA A 2)

end OpenTuring.Search.Arithmetic.CantorEpochs
