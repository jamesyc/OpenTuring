module
public import OpenTuring.Encoding.Pairing.ModelDecode

@[expose] public section
namespace OpenTuring.Encoding.Pairing.Cursor
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic OpenTuring.Internal
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

noncomputable abbrev tail (p : V) := cantorRight p
theorem back {p i x y : V} (eq : p+i = cantor x y) (bound : i ≤ y) :
    cantorLeft p = x+i ∧ tail p+i = y := by
  obtain ⟨z,rfl⟩ := le_iff_exists_add.mp bound
  have e : p = cantor (x+i) z := by
    apply add_right_cancel (b := i)
    rw [eq,cantor_factor x,cantor_factor (x+i),add_assoc x i z,add_assoc,add_comm z i]
  simp [e,tail,add_comm]

theorem tail_bound {p i x y : V} (eq : p+i = cantor x y) :
    tail p < x+y ∨ tail p ≤ y := by
  by_cases h : tail p < x+y
  · exact .inl h
  right
  have e : cantor (cantorLeft p) (tail p) = p := cantor_encode_decode _
  have le : x+y ≤ cantorLeft p + tail p := le_trans (le_of_not_gt h) (by simp)
  rcases le.eq_or_lt with same | lt
  · rw [← e,cantor_factor (cantorLeft p),cantor_factor x,←same,add_assoc] at eq
    exact le_iff_exists_add.mpr ⟨i,(add_left_cancel eq).symm⟩
  · have bad := cantor_diagonal_lt _ _ _ _ lt
    rw [eq.symm,e] at bad
    exact False.elim ((_root_.not_lt_of_ge (by simp)) bad)

theorem twice_tail (p : V) : tail p + tail p ≤ p := by
  obtain ⟨x,y,rfl⟩ := cantor_surjective p
  simp only [tail,cantorRight_pair]
  rw [cantor_factor]
  exact _root_.add_le_add (le_trans (by simp) (le_cantor_left _ _)) le_rfl

theorem zeros {p i y : V} (eq : p+i = cantor 0 y) (le : i ≤ tail p) :
    tail p+i = y := by
  have := tail_bound eq
  rw [zero_add] at this
  exact (back eq (le_trans le (this.elim le_of_lt id))).2

/-- Cantor code at the end of a diagonal. -/
noncomputable abbrev diagonalEnd (x : V) := cantor 0 x

theorem diagonalEnd_mono {a b : V} (h : a ≤ b) : diagonalEnd a ≤ diagonalEnd b := by
  rcases h.eq_or_lt with rfl | lt
  · rfl
  · exact (cantor_diagonal_lt _ _ _ _ (by simpa only [zero_add] using lt)).le

theorem diagonalEnd_right_le (p : V) : diagonalEnd (cantorRight p) ≤ p := by
  obtain ⟨a,b,rfl⟩ := cantor_surjective p
  rw [cantorRight_pair]
  rcases zero_or_succ a with rfl | ⟨a,rfl⟩
  · rfl
  · exact (cantor_diagonal_lt _ _ _ _ (by simp)).le

theorem right_succ_le (p : V) : cantorRight (p+1) ≤ cantorRight p+1 := by
  obtain ⟨a,b,rfl⟩ := cantor_surjective p
  rw [cantorRight_pair]
  rcases zero_or_succ a with rfl | ⟨a,rfl⟩
  · rw [← cantor_wrap, cantorRight_pair]
    simp
  · rw [← cantor_next, cantorRight_pair]

theorem right_add_le (p r : V) : cantorRight (p+r) ≤ cantorRight p+r := by
  induction r using ISigma1.sigma1_succ_induction with
  | hP => definability
  | zero => simp
  | succ r ih =>
    rw [← add_assoc, ← add_assoc]
    exact (right_succ_le _).trans (_root_.add_le_add ih le_rfl)

theorem right_after_diagonalEnd_lt (a r : V) (pos : 0 < r) : cantorRight (diagonalEnd a + r) < r := by
  obtain ⟨r,rfl⟩ := eq_succ_of_pos pos
  have e : diagonalEnd a + (r+1) = cantor (a+1) 0 + r := by rw [cantor_wrap]; ac_rfl
  rw [e]
  have bound := right_add_le (cantor (a+1) 0) r
  rw [cantorRight_pair, zero_add] at bound
  exact lt_of_le_of_lt bound (by simp)

theorem twice_le_diagonalEnd (x : V) : x+x ≤ diagonalEnd x := by
  simpa only [cantorRight_pair] using OpenTuring.Encoding.Pairing.Cursor.twice_tail (diagonalEnd x)

theorem lt_diagonalEnd {x : V} (pos : 0 < x) : x < diagonalEnd x :=
  lt_of_lt_of_le (lt_add_of_pos_right _ pos) (twice_le_diagonalEnd x)

end OpenTuring.Encoding.Pairing.Cursor
