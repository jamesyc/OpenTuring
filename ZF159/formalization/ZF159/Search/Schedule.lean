module
public import ZF159.Search.Exposure
public import ZF159.Search.Compiler

@[expose] public section
namespace ZF159.Model
open OpenTuring.Encoding.Pairing.Cursor
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open OpenTuring.Internal OpenTuring.ArithmeticModel
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]

noncomputable section

private abbrev iterateEnd : Nat → V → V
  | 0, p => p
  | i+1, p => diagonalEnd (iterateEnd i p)

private theorem iterateEnd_lt (i : Nat) {p q : V} (lt : p < q) : iterateEnd i p < iterateEnd i q := by
  induction i with
  | zero => exact lt
  | succ i ih => exact cantor_diagonal_lt 0 _ 0 _ (by simpa only [zero_add] using ih)

private theorem drain {k i : V} (hk : 2 ≤ k) (hi : 0 < i) :
    ∀ p n, Avoids k n p → p < i+n → ∃ r, Avoids k 0 r ∧ r ≤ p ∧ r < i := by
  let : ℒₒᵣ-relation₃ (Avoids (V := V)) := avoids_defined
  apply OpenTuring.ArithmeticModel.order_induction (P := fun p =>
    ∀ n, Avoids k n p → p < i+n → ∃ r, Avoids k 0 r ∧ r ≤ p ∧ r < i)
  · definability
  intro p outer
  apply OpenTuring.ArithmeticModel.order_induction (P := fun n =>
    Avoids k n p → p < i+n → ∃ r, Avoids k 0 r ∧ r ≤ p ∧ r < i)
  · definability
  intro n inner run small
  rcases zero_or_succ n with rfl | ⟨n,rfl⟩
  · exact ⟨p,run,le_rfl,by simpa only [add_zero] using small⟩
  obtain ⟨m,q,next,cost,depth,onZero,_⟩ := advance hk (by simp) run
  have below : q ≤ p := (le_cantor_right 0 q).trans cost
  have small' : q < i+m := by
    rcases zero_or_succ q with rfl | ⟨q,rfl⟩
    · exact lt_of_lt_of_le hi (by simp)
    · have qp : q+1 < p := (lt_diagonalEnd (by simp)).trans_le cost
      rw [← add_assoc] at small
      exact (qp.trans_le (le_iff_lt_succ.mpr small)).trans_le
        (_root_.add_le_add le_rfl (_root_.le_of_add_le_add_right depth))
  rcases below.eq_or_lt with same | lt
  · have zero : p = 0 := by
      by_contra hp
      have lt := lt_diagonalEnd (pos_iff_ne_zero.mpr hp)
      exact (_root_.not_lt_of_ge (same ▸ cost)) lt
    exact inner m (by rw [onZero zero]; simp) (same ▸ next) (same ▸ small')
  · obtain ⟨r,exposed,le,lt'⟩ := outer q lt m next small'
    exact ⟨r,exposed,le.trans lt.le,lt'⟩

private theorem release {k i : V} (hk : 2 ≤ k) (hi : 0 < i)
    (steps : Nat) {n p : V} (depth : (steps:V) ≤ n) (run : Avoids k n p)
    (bound : p < iterateEnd steps i) : ∃ r, Avoids k 0 r ∧ r ≤ p ∧ r < i := by
  induction steps generalizing n p with
  | zero => exact drain hk hi p n run (bound.trans_le (by simp))
  | succ steps ih =>
    have hn : 0 < n := lt_of_lt_of_le (Nat.cast_lt.mpr (Nat.zero_lt_succ _)) depth
    obtain ⟨m,q,next,cost,counts,_,_⟩ := advance hk hn run
    have smaller : q < iterateEnd steps i := by
      by_contra! le
      exact (_root_.not_lt_of_ge ((diagonalEnd_mono le).trans cost)) bound
    rw [Nat.cast_succ] at depth
    obtain ⟨r,exposed,le,lt⟩ := ih (_root_.le_of_add_le_add_right (depth.trans counts)) next smaller
    exact ⟨r,exposed,le.trans ((le_cantor_right 0 q).trans cost),lt⟩

private abbrev B3 (x : V) := cantor 3 x
private abbrev Pad (x : V) := B3 (B3 (B3 x))

private theorem padBounds {x : V} (h : 4 ≤ x) :
    B3 x ≤ iterateEnd 2 x ∧ B3 (B3 x) ≤ iterateEnd 4 x ∧ Pad x ≤ iterateEnd 6 x := by
  have size : ∀ x : V, 4 ≤ x → 4 ≤ B3 x := fun x h => h.trans (le_cantor_right 3 x)
  have b := B3_le x h
  have bb := (B3_le _ (size _ h)).trans (diagonalEnd_mono (diagonalEnd_mono b))
  exact ⟨b,bb,(B3_le _ (size _ (size _ h))).trans (diagonalEnd_mono (diagonalEnd_mono bb))⟩

private def Barrier (l y : V) : Prop :=
  ∀ k n p j, 2 ≤ k → l ≤ n → Avoids k n p → p+j=y →
    ∃ r, Avoids k 0 r ∧ r ≤ p ∧ r < j

open scoped Classical

/-- An aligned triple retains the offset. An incomplete triple uses the
bound before that command has read any collision field. -/
private theorem pad_barrier {l y : V} (hl : (3:V) ≤ l) (hy : (4:V) ≤ y)
    (strong : Barrier (l+1) y) : Barrier l (Pad y) := by
  intro k n p j hk hn run eq
  have depth := hl.trans hn
  have pos : 0 < n := lt_of_lt_of_le (by simp : (0:V) < 3) depth
  have p_le : p ≤ Pad y := le_iff_exists_add.mpr ⟨j,eq.symm⟩
  have fY : 4 ≤ B3 y := hy.trans (le_cantor_right _ _)
  have fYY : 4 ≤ B3 (B3 y) := fY.trans (le_cantor_right _ _)
  by_cases fits : j ≤ y
  · obtain ⟨a,rest⟩ := back eq (fits.trans (le_trans (le_cantor_right _ _) (le_cantor_right _ _)))
    obtain ⟨b,rest⟩ := back rest (fits.trans (le_cantor_right _ _))
    obtain ⟨c,rest⟩ := back rest fits
    have unpack {z : V} (h : cantorLeft z = 3+j) : z = cantor (3+j) (cantorRight z) := by
      rw [← h]
      exact (cantor_encode_decode z).symm
    have code : p = cantor (3+j) (cantor (3+j) (cantor (3+j) (cantorRight (cantorRight (cantorRight p))))) := by
      calc
        p = cantor (3+j) (cantorRight p) := unpack a
        _ = cantor (3+j) (cantor (3+j) (cantorRight (cantorRight p))) := congrArg _ (unpack b)
        _ = _ := congrArg (fun q => cantor (3+j) (cantor (3+j) q)) (unpack c)
    rw [code] at run
    have reached := triple hk pos run
    obtain ⟨r,exposed,le,lt⟩ := strong _ _ _ _ hk (by
      have m := _root_.add_le_add hn (le_rfl (a := (1:V)))
      exact m.trans (by simp [add_assoc])) reached rest
    exact ⟨r,exposed,le.trans ((cantorRight_le _).trans ((cantorRight_le _).trans (cantorRight_le _))),lt⟩
  · have gt : y < j := lt_of_not_ge fits
    have nonzero : 0 < j := lt_of_le_of_lt (by simp) gt
    by_cases fitOne : j ≤ B3 (B3 y)
    · obtain ⟨tag,_⟩ := back eq fitOne
      have ax : 2 ≤ cantorLeft p := by
        rw [tag]
        exact (Nat.cast_le.mpr (by decide : 2 ≤ 3)).trans (by simp)
      obtain ⟨m,q,next,cost,_,_,more⟩ := advance hk pos run
      have six : (6:V) ≤ m := by
        have plus : (3:V)+1+1+1 ≤ n+1+1+1 :=
          _root_.add_le_add (_root_.add_le_add (_root_.add_le_add depth le_rfl) le_rfl) le_rfl
        exact (show (6:V) ≤ n+1+1+1 by
          simpa only [one_add_one_eq_two, two_add_one_eq_three, three_add_one_eq_four,
            show (4:V)+1+1 = 6 by norm_num] using plus).trans (more ax)
      by_cases fitsTwo : j ≤ B3 y
      · have pBound := p_le.trans_lt ((padBounds hy).2.2.trans_lt (iterateEnd_lt 6 gt))
        have cut : q < iterateEnd 5 j := by
          by_contra! le
          exact (_root_.not_lt_of_ge ((diagonalEnd_mono le).trans cost)) pBound
        obtain ⟨r,atBottom,le,lt⟩ := release hk nonzero 5 ((Nat.cast_le.mpr (by decide : 5 ≤ 6)).trans six) next cut
        exact ⟨r,atBottom,le.trans ((le_cantor_right 0 q).trans cost),lt⟩
      · have gt' := lt_of_not_ge fitsTwo
        have four : Pad y ≤ iterateEnd 4 (B3 y) := (padBounds fY).2.1
        have pBound := p_le.trans_lt (four.trans_lt (iterateEnd_lt 4 gt'))
        have cut : q < iterateEnd 3 j := by
          by_contra! le
          exact (_root_.not_lt_of_ge ((diagonalEnd_mono le).trans cost)) pBound
        obtain ⟨r,atBottom,le,lt⟩ := release hk nonzero 3 (depth.trans (by
          have nle := more ax
          exact (by simp [add_assoc] : n ≤ n+1+1+1).trans nle)) next cut
        exact ⟨r,atBottom,le.trans ((le_cantor_right 0 q).trans cost),lt⟩
    · have gt' := lt_of_not_ge fitOne
      have pBound := p_le.trans_lt ((B3_le _ fYY).trans_lt (iterateEnd_lt 2 gt'))
      exact release hk nonzero 2 ((Nat.cast_le.mpr (by decide : 2 ≤ 3)).trans depth) run pBound

private theorem one_two_three : (1:V)+1+1 = 3 := by
  rw [one_add_one_eq_two,two_add_one_eq_three]

private theorem padded {p : V}
    (next : ∀ w, w ≠ 0 → stops ⟨w,0,p,0,0⟩) : Wins (Pad p) := by
  intro w t d h nz
  have progress := axiom_run w t p d h 1 3 3 nz
  have dh : d+3 ≠ 1 := ne_of_gt (lt_of_lt_of_le (by norm_num : (1:V) < 3) (by simp))
  have hh : h+3 ≠ 1 := ne_of_gt (lt_of_lt_of_le (by norm_num : (1:V) < 3) (by simp))
  simp only [axWord, one_two_three, Frame.axiomNext, cantorLeft_pair, cantorRight_pair,
    ite_eq_right (show ¬(h+3 = 1 ∨ d+3 = 1) from fun eq => eq.elim hh dh)] at progress
  exact progress (next _ (pushed (pushed (pushed (pushed (pushed nz _) _) _) _) _))

private theorem shifted {u : V} (wins : Wins u) : Wins (Pad (diagonalEnd u)) := by
  intro w t d h nz
  have progress := axiom_run w t (diagonalEnd u) d h 1 3 3 nz
  have dh : d+3 ≠ 1 := ne_of_gt (lt_of_lt_of_le (by norm_num : (1:V) < 3) (by simp))
  have hh : h+3 ≠ 1 := ne_of_gt (lt_of_lt_of_le (by norm_num : (1:V) < 3) (by simp))
  simp only [axWord, one_two_three, Frame.axiomNext, cantorLeft_pair, cantorRight_pair,
    ite_eq_right (show ¬(h+3 = 1 ∨ d+3 = 1) from fun eq => eq.elim hh dh)] at progress
  let lower := cantor (OpenTuring.Calculus.GuardedHull.distribution 1 (d+3) (h+3))
    (cantor (OpenTuring.Calculus.GuardedHull.cAxA7 1 (d+3) (h+3) d)
      (cantor (OpenTuring.Calculus.GuardedHull.cQ d h) (cantor t w)))
  let bundle := OpenTuring.Calculus.GuardedHull.bundled 1 (d+3) (h+3)
  have pos : lower ≠ 0 := pushed (pushed (pushed (pushed nz _) _) _) _
  have choose := skip (cantor bundle lower) 0 u 0 0 (pushed pos bundle)
  rw [cantorRight_pair, cantorLeft_pair] at choose
  exact progress (choose (wins lower 0 0 bundle pos))

private theorem shiftless {u : V} (wins : Wins u) :
    ∀ w, w ≠ 0 → stops ⟨w,0,B3 (B3 (diagonalEnd u)),0,0⟩ := by
  intro w nz
  have progress := axiom_run w 0 u 0 0 1 3 0 nz
  have h1 : (0:V) ≠ 1 := Ne.symm _root_.one_ne_zero
  have h2 : (3:V) ≠ 1 := ne_of_gt (by norm_num : (1:V) < 3)
  simp only [axWord, one_two_three, Frame.axiomNext, cantorLeft_pair, cantorRight_pair, zero_add,
    ite_eq_right (show ¬((0:V) = 1 ∨ (3:V) = 1) from fun eq => eq.elim h1 h2)] at progress
  exact progress (wins _ 0 0 0 (pushed (pushed (pushed (pushed (pushed nz _) _) _) _) _))

private theorem barrier_of_wins {l y : V} (hl : (3:V) ≤ l) (big : y ≤ l) (win : Wins y) :
    Barrier l y := by
  intro k n p j hk hn run eq
  rcases zero_or_succ j with rfl | ⟨j,rfl⟩
  · rw [add_zero] at eq
    subst p
    obtain ⟨w,t,d,h,shape,no⟩ := run
    exact False.elim (no (win w t d h
      (OpenTuring.Search.StackTrials.nonempty shape hk (lt_of_lt_of_le (by simp : (0:V) < 3) (hl.trans hn)))))
  · have small : p ≤ n := (le_iff_exists_add.mpr ⟨_,eq.symm⟩).trans (big.trans hn)
    exact drain hk (by simp) p n run (small.trans_lt (lt_add_of_pos_left _ (by simp)))

private def Covered (l y : V) : Prop :=
  y = B3 (cantorRight y) ∧ 4 ≤ cantorRight y ∧ Barrier l y ∧ Barrier l (cantorRight y)

/-- Build padding in the arithmetic model. Existence induction avoids an
external list of nonstandard length and accounts for either header length. -/
private theorem cover {u : V} (hu : (4:V) ≤ u) (wins : Wins u) : ∃ y, Covered (3:V) y := by
  let base := Pad (Pad (diagonalEnd u))
  have baseShape : base = B3 (cantorRight base) := by dsimp [base]; rw [cantorRight_pair]
  have baseTail : (4:V) ≤ cantorRight base := by
    dsimp [base]
    rw [cantorRight_pair]
    exact hu.trans ((le_cantor_right 0 u).trans (by
      repeat' first | exact le_rfl | apply le_trans _ (le_cantor_right (3:V) _)))
  have baseWin : Wins base := padded (fun w nz => shifted wins w 0 0 0 nz)
  have baseTailWin : Wins (cantorRight base) := by
    dsimp [base]
    rw [cantorRight_pair]
    exact padded (shiftless wins)
  have build : ∀ d : V, ∀ l, 3 ≤ l → base ≤ l+d → ∃ y, Covered l y := by
    apply OpenTuring.ArithmeticModel.induction (P := fun d => ∀ l, 3 ≤ l → base ≤ l+d → ∃ y, Covered l y)
    · let : ℒₒᵣ-relation₃ (Avoids (V := V)) := avoids_defined
      unfold Covered Barrier
      definability
    · intro l hl big
      rw [add_zero] at big
      exact ⟨base,baseShape,baseTail,barrier_of_wins hl big baseWin,
        barrier_of_wins hl ((cantorRight_le _).trans big) baseTailWin⟩
    · intro d ih l hl big
      have more : base ≤ (l+1)+d := by rwa [add_assoc,add_comm (1:V)]
      obtain ⟨y,shape,lo,short,long⟩ := ih (l+1) (hl.trans (by simp)) more
      refine ⟨Pad y,?_,?_,pad_barrier hl (lo.trans (cantorRight_le _)) short,?_⟩
      · rw [cantorRight_pair]
      · rw [cantorRight_pair]
        exact lo.trans ((cantorRight_le _).trans ((le_cantor_right 3 _).trans (le_cantor_right 3 _)))
      · rw [cantorRight_pair, show B3 (B3 y) = Pad (cantorRight y) from congrArg (fun z => B3 (B3 z)) shape]
        exact pad_barrier hl lo long
  exact build base 3 le_rfl (by simp)


private abbrev padding : Nat → V → V
  | 0, y => y
  | l+1, y => B3 (padding l y)

private abbrev residual : Nat → V → V
  | 0, z => z
  | l+1, z => residual l (cantorRight z)

private theorem padding_large (l : Nat) {y : V} (h : (4:V) ≤ y) : 4 ≤ padding l y := by
  induction l with
  | zero => exact h
  | succ l ih => exact ih.trans (le_cantor_right _ _)

private theorem residual_le (l : Nat) (z : V) : residual l z ≤ z := by
  induction l generalizing z with
  | zero => rfl
  | succ l ih => exact (ih (cantorRight z)).trans (cantorRight_le z)

private theorem header_bound (l : Nat) {y z j k n : V} (hy : 4 ≤ y) (barrier : Barrier 3 y)
    (hk : 2 ≤ k) (hn : 3 ≤ n) (eq : z+j=padding l y) (next : Avoids k n (residual l z)) :
    ∃ r, Avoids k 0 r ∧ r ≤ residual l z ∧ r < j := by
  induction l generalizing z with
  | zero => exact barrier k n z j hk hn next eq
  | succ l ih =>
    by_cases bound : j ≤ padding l y
    · exact ih (back eq bound).2 next
    · have gt := lt_of_not_ge bound
      have zj : z ≤ padding (l+1) y := le_iff_exists_add.mpr ⟨_,eq.symm⟩
      have limit : B3 (padding l y) < iterateEnd 2 j :=
        (B3_le _ (padding_large l hy)).trans_lt (iterateEnd_lt 2 gt)
      exact release hk (lt_of_le_of_lt (by simp) gt) 2
        ((Nat.cast_le.mpr (by decide : 2 ≤ 3)).trans hn) next
        ((residual_le _ _).trans_lt (zj.trans_lt limit))

private def Renewal (e m : V) : Prop :=
  Avoids e 0 m ∧ m ≤ e+1 ∧ (e < 5 → m = 0)

private theorem renew {y e m j : V} (cover : Covered 3 y) (lo : 2 ≤ e)
    (start : Renewal e m) (eq : (m+e)+j = Pad y) :
    ∃ r, Renewal (e+1) r ∧ r < j := by
  obtain ⟨run,bound,small⟩ := start
  obtain ⟨steps,limit,short⟩ := clean_exposure lo bound small run
  obtain ⟨shape,large,b3,b4⟩ := cover
  have hk : 2 ≤ e+1 := lo.trans (by simp)
  have new : ∃ r, Avoids (e+1) 0 r ∧ r ≤ tail3 (m+e) ∧ r < j := by
    rcases steps with long | three
    · have hp : Pad y = padding 4 (cantorRight y) :=
        congrArg Pad shape
      obtain ⟨r,atBottom,le,lt⟩ := header_bound 4 large b4 hk (le_rfl (a := (3:V))) (eq.trans hp) long
      exact ⟨r,atBottom,le.trans (cantorRight_le _),lt⟩
    · exact header_bound 3 (large.trans (cantorRight_le _)) b3 hk
        (Nat.cast_le.mpr (by decide : 3 ≤ 5)) eq three
  obtain ⟨r,exposed,le,lt⟩ := new
  refine ⟨r,⟨exposed,(le.trans limit).trans (by simp [add_assoc]),?_⟩,lt⟩
  intro young
  have earlier : e < 5 := (show e ≤ e+1 from by simp).trans_lt young
  exact nonpos_iff_eq_zero.mp (le.trans_eq (short earlier))

/-- The first exposure at the padded target would halt. All earlier
exposures stay below that target, so no arithmetic model can avoid it. -/
theorem renewal_halts {u : V} (hu : (4:V) ≤ u) (win : Wins u) :
    ¬ Avoids (2:V) 0 0 := by
  intro no
  obtain ⟨y,covered⟩ := cover hu win
  let N := Pad y
  have enough : (2:V) ≤ N := by
    have depth := covered.2.1.trans ((cantorRight_le _).trans
      ((le_cantor_right 3 _).trans ((le_cantor_right 3 _).trans (le_cantor_right 3 _))))
    exact (Nat.cast_le.mpr (by decide : 2 ≤ 4)).trans depth
  have found : ∀ t : V, ∃ m, Renewal (2+t) m ∧ m+(2+t) ≤ N := by
    apply OpenTuring.ArithmeticModel.induction (P := fun t => ∃ m, Renewal (2+t) m ∧ m+(2+t) ≤ N)
    · let : ℒₒᵣ-relation₃ (Avoids (V := V)) := avoids_defined
      unfold Renewal
      definability
    · refine ⟨0,⟨?_,by simp,fun _ => rfl⟩,?_⟩
      · simpa only [add_zero] using no
      · simpa only [zero_add, add_zero] using enough
    · intro t ih
      rw [← add_assoc]
      let e := 2+t
      obtain ⟨m,run,le⟩ := ih
      obtain ⟨j,eq⟩ := le_iff_exists_add.mp le
      obtain ⟨r,reached,lt⟩ := renew covered (by simp [e]) run eq.symm
      refine ⟨r,reached,?_⟩
      calc
        r+(e+1) = (r+1)+e := by ac_rfl
        _ ≤ j+e := _root_.add_le_add (succ_le_iff_lt.mpr lt) le_rfl
        _ ≤ (m+e)+j := by rw [add_assoc, add_comm j e]; simp
        _ = N := eq.symm
  obtain ⟨r,_,bound⟩ := found N
  have lt : N < 2+N := lt_add_of_pos_left _ (by simp)
  exact (_root_.not_lt_of_ge bound) (lt.trans_le (by simp))


end
end ZF159.Model
