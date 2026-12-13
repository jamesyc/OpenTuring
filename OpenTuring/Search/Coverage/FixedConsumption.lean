module
public import OpenTuring.Encoding.Pairing.Cursor
public import OpenTuring.Arithmetic.FullInduction

/-! Coverage of trials with residual input in an arithmetic model. The local
transition laws are about reachable dispatch states, with k the next trial,
n the stack depth and p the unread input. The padding argument uses internal
induction and does not iterate a Lean function a nonstandard number of times. -/
@[expose] public section
namespace OpenTuring.Search.Coverage.FixedConsumption
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic OpenTuring.Internal
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]

open OpenTuring.Encoding.Pairing.Cursor
noncomputable abbrev dropFour (p : V) := tail (tail (tail (tail p)))

structure Laws (R : V → V → V → Prop) : Prop where
  initial : R 2 0 0
  restart : ∀ k p, 2 ≤ k → R k 0 p → ∃ m, 2 ≤ m ∧ R (k+1) m (dropFour (p+k))
  step : ∀ k n p, 2 ≤ k → 0 < n → R k n p → ∃ m q, R k m q ∧
    ((n = m+1 ∧ cantorLeft p < 2 ∧ q ≤ tail p) ∨
     (n < m ∧ 2 ≤ cantorLeft p ∧ q = dropFour p))

private noncomputable def suffix (y : V) := cantor 0 (cantor 0 (cantor 0 y))
private theorem suffix_back {p i x : V} (eq : p+i = suffix x)
    (le : i ≤ tail (tail (tail p))) : tail (tail (tail p))+i = x := by
  have h := le_trans le (cantorRight_le _)
  exact zeros (zeros (zeros eq (le_trans h (cantorRight_le _))) h) le

variable {R : V → V → V → Prop}

/-- Ordinary runs use well-founded induction. In a nonstandard model
the projection of the reachable configurations must be definable. -/
def Induction (R : V → V → V → Prop) : Prop :=
  WellFounded ((· < ·) : V → V → Prop) ∨ ℒₒᵣ-relation₃ R

private theorem strong (ind : Induction R) {P : V → Prop}
    (defined : (ℒₒᵣ-relation₃ R) → ℒₒᵣ-predicate P)
    (step : ∀ p, (∀ q < p, P q) → P p) : ∀ p, P p := by
  rcases ind with wf | df
  · exact fun p => wf.induction p step
  · exact OpenTuring.ArithmeticModel.order_induction (defined df) step

private theorem drain (laws : Laws R) (ind : Induction R) {k i : V}
    (hk : 2 ≤ k) (hi : 0 < i) :
    ∀ p n, R k n p → p < i+n → ∃ r, R k 0 r ∧ r < i := by
  refine strong ind (P := fun p => ∀ n, R k n p → p < i+n → ∃ r, R k 0 r ∧ r < i) ?_ ?_
  · intro h; definability
  intro p outer
  refine strong ind (P := fun n => R k n p → p < i+n → ∃ r, R k 0 r ∧ r < i) ?_ ?_
  · intro h; definability
  intro n inner run small
  rcases zero_or_succ n with rfl | ⟨n,rfl⟩
  · exact ⟨p,run,by simpa using small⟩
  obtain ⟨m,q,next,edge⟩ := laws.step k _ p hk (by simp) run
  have short : q ≤ tail p ∧ n ≤ m := by
    rcases edge with ⟨same,_,le⟩ | ⟨lt,_,rfl⟩
    · exact ⟨le,le_of_eq (add_right_cancel same)⟩
    · exact ⟨le_trans (cantorRight_le _) (le_trans (cantorRight_le _) (cantorRight_le _)),
        le_trans (by simp) lt.le⟩
  have smaller : q < i+m := by
    rcases zero_or_succ q with rfl | ⟨q,rfl⟩
    · exact lt_of_lt_of_le hi (by simp)
    have less : q+1+1 ≤ p := le_trans (_root_.add_le_add short.1
      (le_trans (by simp : (1:V) ≤ q+1) short.1)) (twice_tail p)
    rw [←add_assoc] at small
    exact lt_of_lt_of_le ((succ_le_iff_lt.mp less).trans_le (le_iff_lt_succ.mpr small))
      (_root_.add_le_add le_rfl short.2)
  rcases (le_trans short.1 (cantorRight_le _)).eq_or_lt with rfl | lt
  · rcases edge with ⟨same,_,_⟩ | ⟨_,bad,_⟩
    · exact inner m (by rw [add_right_cancel same]; simp) next smaller
    · have zero : q = 0 := by
        have le := le_trans (_root_.add_le_add short.1 short.1) (twice_tail q)
        simpa using le
      rw [zero, ← cantor_zero (V := V), cantorLeft_pair] at bad
      simp at bad
  · exact outer q lt m next smaller

/-- A barrier at y says that a trial i below y must leave less than i
unread. At distance zero it precludes reachability altogether. -/
private def Barrier (R : V → V → V → Prop) (l y : V) : Prop :=
  ∀ k n p i, 2 ≤ k → l ≤ n → R k n p → p+i = y → ∃ r, R k 0 r ∧ r < i

private theorem pad {l y : V} (laws : Laws R) (ind : Induction R) (hl : 2 ≤ l)
    (b : Barrier R (l+1) y) : Barrier R l (cantor 2 (suffix y)) := by
  intro k n p i hk hn run eq
  have high := le_trans hl hn
  obtain ⟨m,q,next,edge⟩ := laws.step k n p hk (lt_of_lt_of_le (by simp) high) run
  have live : 0 < m := by
    apply succ_le_iff_lt.mp
    rw [zero_add]
    rcases edge with ⟨rfl,_⟩ | ⟨lt,_⟩
    · rw [← one_add_one_eq_two] at high
      exact le_of_add_le_add_right high
    · exact le_trans (by simp : (1:V) ≤ 2) (le_trans high lt.le)
  by_cases bound : i ≤ suffix y
  · obtain ⟨cmd,rest⟩ := back eq bound
    rcases edge with ⟨_,bad,_⟩ | ⟨lt,_,rfl⟩
    · rw [cmd] at bad
      exact False.elim ((_root_.not_lt_of_ge (by simp)) bad)
    by_cases le : i ≤ dropFour p
    · exact b k m _ i hk (succ_le_iff_lt.mpr (lt_of_le_of_lt hn lt)) next (suffix_back rest le)
    · have lt := lt_of_not_ge le
      exact drain laws ind hk (lt_of_le_of_lt (by simp) lt) _ _ next
        (lt_of_lt_of_le lt (by simp))
  · have lt := lt_of_not_ge bound
    have len : tail p ≤ i := by
      rcases tail_bound eq with h | h
      · rw [add_comm,← one_add_one_eq_two,←add_assoc] at h
        exact le_trans (le_iff_lt_succ.mpr h) (succ_le_iff_lt.mpr lt)
      · exact le_trans h lt.le
    have short : q ≤ tail p := by
      rcases edge with ⟨_,_,le⟩ | ⟨_,_,rfl⟩
      · exact le
      · exact le_trans (cantorRight_le _) (le_trans (cantorRight_le _) (cantorRight_le _))
    exact drain laws ind hk (lt_of_le_of_lt (by simp) lt) _ _ next
      (lt_of_le_of_lt (le_trans short len) (lt_add_of_pos_right i live))

private theorem barrier_of_missed (laws : Laws R) (ind : Induction R) (x : V)
    (miss : ∀ k n, 2 ≤ k → x+2 ≤ n → ¬ R k n x) :
    ∃ y, 2 ≤ y ∧ Barrier R 2 y := by
  have build : ∀ d : V, ∀ l, 2 ≤ l → x+2 ≤ l+d → ∃ y, Barrier R l y := by
    refine strong ind (P := fun d => ∀ l, 2 ≤ l → x+2 ≤ l+d → ∃ y, Barrier R l y) ?_ ?_
    · intro h; unfold Barrier; definability
    intro d ih l hl big
    rcases zero_or_succ d with rfl | ⟨d,rfl⟩
    · rw [add_zero] at big
      refine ⟨x,?_⟩
      intro k n p i hk hn run eq
      have high := le_trans big hn
      rcases zero_or_succ i with rfl | ⟨j,rfl⟩
      · rw [add_zero] at eq
        exact False.elim (miss k n hk high (eq ▸ run))
      have px : p ≤ x := le_iff_exists_add.mpr ⟨_,eq.symm⟩
      have pn := le_trans px (le_trans (by simp : x ≤ x+2) high)
      exact drain laws ind hk (by simp) _ _ run (lt_of_le_of_lt pn (lt_add_of_pos_left _ (by simp)))
    · have add : x+2 ≤ (l+1)+d := by rwa [add_assoc,add_comm (1:V)]
      obtain ⟨y,by'⟩ := ih d (by simp) (l+1) (le_trans hl (by simp)) add
      exact ⟨_,pad laws ind hl by'⟩
  obtain ⟨y,b⟩ := build x (2+1) (by simp) (by rw [add_comm x]; exact _root_.add_le_add (by simp) le_rfl)
  exact ⟨_,le_cantor_left _ _,pad laws ind le_rfl b⟩

/-- No definable run satisfying the dispatch laws can miss an input,
even in a model with nonstandard natural numbers. -/
theorem coverage (laws : Laws R) (ind : Induction R) (x : V) :
    ∃ k n, 2 ≤ k ∧ x+2 ≤ n ∧ R k n x := by
  by_contra bad
  obtain ⟨y,large,b⟩ := barrier_of_missed laws ind x
    (fun k n hk hn r => bad ⟨k,n,hk,hn,r⟩)
  let t := cantor 0 (suffix y)
  have big : 2 ≤ t :=
    le_trans large (le_trans (le_cantor_right _ _) (le_trans (le_cantor_right _ _)
      (le_trans (le_cantor_right _ _) (le_cantor_right _ _))))
  have bound : ∀ z : V, ∃ p, R (2+z) 0 p ∧ p+(2+z) ≤ t := by
    refine strong ind (P := fun z => ∃ p, R (2+z) 0 p ∧ p+(2+z) ≤ t) ?_ ?_
    · intro h; definability
    intro z ih
    rcases zero_or_succ z with rfl | ⟨z,rfl⟩
    · exact ⟨0,by simpa using laws.initial,by simpa using big⟩
    rw [← add_assoc]
    let k := 2+z
    have hk : 2 ≤ k := by simp [k]
    obtain ⟨p,run,le⟩ := ih z (by simp)
    obtain ⟨i,eq⟩ := le_iff_exists_add.mp le
    obtain ⟨m,hm,next⟩ := laws.restart k p hk run
    have small : ∃ r, R (k+1) 0 r ∧ r < i := by
      have high := le_trans hk (by simp : k ≤ k+1)
      by_cases hi : i ≤ dropFour (p+k)
      · have ht := le_trans hi (le_trans (cantorRight_le _)
          (le_trans (cantorRight_le _) (cantorRight_le _)))
        exact b _ _ _ i high hm next (suffix_back (zeros eq.symm ht) hi)
      · have lt := lt_of_not_ge hi
        exact drain laws ind high (lt_of_le_of_lt (by simp) lt) _ _ next
          (lt_of_lt_of_le lt (by simp))
    obtain ⟨r,rr,lt⟩ := small
    refine ⟨r,rr,?_⟩
    rw [eq,← add_assoc,add_comm r,add_assoc]
    exact _root_.add_le_add (by simp) (succ_le_iff_lt.mpr lt)
  obtain ⟨p,_,le⟩ := bound t
  have lt : t < 2+t := lt_add_of_pos_left _ (by simp)
  exact (_root_.not_lt_of_ge le) (lt_of_lt_of_le lt (by simp))

end OpenTuring.Search.Coverage.FixedConsumption
