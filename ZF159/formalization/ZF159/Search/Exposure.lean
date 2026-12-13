module
public import ZF159.Search.Trial

@[expose] public section
namespace ZF159.Model
open OpenTuring.Encoding.Pairing.Cursor
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open OpenTuring.Internal OpenTuring.ArithmeticModel OpenTuring.Search.StackTrials
open OpenTuring.RegisterMachine OpenTuring.RegisterMachine.Blocks.Eight
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]

noncomputable section
open scoped Classical

abbrev tail3 (x : V) := tail (tail (tail x))

theorem exposure {e m : V} (lower : (2:V) ≤ e) (run : Avoids e 0 m) :
    let z := m+e
    ∃ a : V, a+1+1 = e+cantorLeft z ∧
      (Avoids (e+1) 3 (tail (diagonalEnd (if cantorLeft (tail (tail z)) = a then a else 0) + tail3 z)) ∨
       Avoids (e+1) 5 (tail3 z)) := by
  intro z
  obtain ⟨w,t,d,h,sw,no⟩ := run
  have shape := sw.resolve_right (by
    rintro ⟨l,_,_,bad,_⟩
    exact (ne_of_lt (by simp : (0:V) < l+1)) bad)
  obtain ⟨_,hw,he⟩ := shape
  subst w
  subst h
  obtain ⟨a,code⟩ := two_succ (lower.trans (by simp : e ≤ e + cantorLeft z))
  refine ⟨a,code.symm,?_⟩
  let f : Frame V := ⟨0,e+1,tail z,d,0⟩
  let exe := Arithmetic.execution (V := V) program
  have check : decAt program 18 0 21 19 := by decide +kernel
  have header := exposure_tag exe t m d e
  change exe.run 19 (clean 0 t m 0 d e) 35 (clean 0 (e+1) (tail z) (e+cantorLeft z) d 0) at header
  rw [code] at header
  have stay : ¬ stops (f.axiomNext a) := fun hit =>
    no ((exe.zero check (clean 0 t m 0 d e) rfl).trans
      (header.trans (f.axiom_run exe a)) hit)
  have head : Shape (e+1) ((0:V)+1) (cantor f.top f.stack) 0 := by
    simpa only [zero_add] using (bottom (e+1) (0:V))
  rcases finish_axiom f a (e+1) 0 head stay with ⟨hit,eq⟩ | ⟨miss,eq⟩
  · left
    rw [eq] at hit
    simpa only [f, Frame.hypothesis, Frame.cursor, zero_add, two_add_one_eq_three, one_add_one_eq_two] using hit
  · right
    rw [eq] at miss
    simpa only [f, Frame.cursor, zero_add, one_add_one_eq_two, two_add_one_eq_three, three_add_one_eq_four,
      show (4:V)+1 = 5 by norm_num] using miss

/-- The two initial cursor fields stay within the trial number under the
renewal invariant. -/
theorem tail_le_counter {e m : V} (bound : m ≤ e+1) : tail (m+e) ≤ e := by
  by_contra! gt
  have le := diagonalEnd_mono (succ_le_iff_lt.mpr gt)
  have low := (twice_le_diagonalEnd (e+1)).trans (le.trans (diagonalEnd_right_le (m+e)))
  have high := _root_.add_le_add bound (le_rfl (a := e))
  exact (_root_.not_lt_of_ge (low.trans high)) (by
    rw [← add_assoc]
    exact lt_add_of_pos_right _ (by simp))

private theorem large_bias {e m a : V} (large : (5:V) ≤ e) (bound : m ≤ e+1)
    (code : a+1+1 = e+cantorLeft (m+e)) :
    cantorLeft (tail (tail (m+e))) ≠ a := by
  have ea : e ≤ a+1+1 := by rw [code]; simp
  have a3 : (3:V) ≤ a := by
    have five : (3:V)+1+1 = 5 := by norm_num
    exact _root_.le_of_add_le_add_right (_root_.le_of_add_le_add_right
      (show (3:V)+1+1 ≤ a+1+1 from five ▸ large.trans ea))
  have tri : a+1+1 < cantor a 0 := by
    have one : (0:V) < 2 := by simp
    apply Arithmetic.lt_of_mul_lt_mul_left (a := (2:V))
    rw [cantor_eq, add_zero, mul_zero, add_zero]
    have four : (4:V) ≤ a+1 := by
      have h := _root_.add_le_add a3 (le_rfl (a := (1:V)))
      simpa only [three_add_one_eq_four] using h
    have ltTwo : (2:V) < a := lt_of_lt_of_le (Nat.cast_lt.mpr (by decide : 2 < 3)) a3
    have strict : (2:V)*(a+1+1) < a*4 := by
      calc
        (2:V)*(a+1+1) < 2*(a+a) := mul_lt_mul_of_pos_left (by
          rw [add_assoc,one_add_one_eq_two]
          simpa only [add_comm (2:V) a] using _root_.add_lt_add_left ltTwo a) one
        _ = (2+2)*a := by rw [add_mul,mul_add]
        _ = a*4 := by rw [show (2:V)+2 = 4 by norm_num,mul_comm]
    exact strict.trans_le (mul_le_mul_of_nonneg_left four (by simp))
  let y := tail (tail (m+e))
  have yBound : y ≤ e := (cantorRight_le _).trans (tail_le_counter bound)
  intro bad
  change cantorLeft y = a at bad
  have ge : cantor a 0 ≤ y := by
    obtain ⟨x,w,e⟩ := cantor_surjective y
    rw [←e] at bad ⊢
    rw [cantorLeft_pair] at bad
    subst x
    rcases zero_or_succ w with rfl | ⟨w,rfl⟩
    · rfl
    · exact (cantor_diagonal_lt _ _ _ _ (by simp)).le
  exact (_root_.not_lt_of_ge ((ge.trans yBound).trans ea)) tri

private theorem small_values {e : V} (lo : (2:V) ≤ e) (hi : e < 5) :
    tail (tail e) = 0 := by
  obtain ⟨i,eq⟩ := le_iff_exists_add.mp lo
  have bound : i ≤ 2 := by
    have four : e ≤ 4 := le_iff_lt_succ.mpr (by simpa only [show (4:V)+1 = 5 by norm_num] using hi)
    exact _root_.le_of_add_le_add_left (show (2:V)+i ≤ 2+2 by
      simpa only [← eq, show (2:V)+2 = 4 by norm_num] using four)
  rcases le_two_iff_eq_zero_or_one_or_two.mp bound with rfl | rfl | rfl
  · have val : e = 2 := by simpa only [add_zero] using eq
    rw [val]
    change cantorRight (cantorRight ((2:Nat):V)) = (0:V)
    rw [cantorRight_cast]
    exact cantorRight_cast (V := V) 1
  · have val : e = 3 := by simpa only [two_add_one_eq_three] using eq
    rw [val]
    change cantorRight (cantorRight ((3:Nat):V)) = (0:V)
    rw [cantorRight_cast]
    exact cantorRight_cast (V := V) 0
  · have val : e = 4 := by simpa only [show (2:V)+2 = 4 by norm_num] using eq
    rw [val]
    change cantorRight (cantorRight ((4:Nat):V)) = (0:V)
    rw [cantorRight_cast]
    exact cantorRight_cast (V := V) 1

/-- The clock invariant ensures that exposure never introduces a nonzero bias. -/
theorem clean_exposure {e m : V} (lo : (2:V) ≤ e) (bound : m ≤ e+1) (small : e < 5 → m = 0)
    (run : Avoids e 0 m) :
    let z := m+e
    (Avoids (e+1) 3 (tail (tail3 z)) ∨ Avoids (e+1) 5 (tail3 z)) ∧
    tail3 z ≤ e ∧ (e < 5 → tail3 z = 0) := by
  intro z
  have smallTail (h : e < 5) : tail (tail z) = 0 := by
    dsimp [z]
    rw [small h, zero_add]
    exact small_values lo h
  have small3 (h : e < 5) : tail3 z = 0 := by
    have gz : cantorRight (0:V) = 0 := by simpa only [cantor_zero] using cantorRight_pair (0:V) 0
    change cantorRight (tail (tail z)) = 0
    rw [smallTail h, gz]
  obtain ⟨a,code,out⟩ := exposure lo run
  have zero : (if cantorLeft (tail (tail z)) = a then a else 0) = 0 := by
    by_cases large : (5:V) ≤ e
    · exact ite_eq_right (large_bias large bound code)
    · have fz : cantorLeft (0:V) = 0 := by simpa only [cantor_zero] using cantorLeft_pair (0:V) 0
      rw [smallTail (lt_of_not_ge large), fz]
      split
      · exact ‹(0:V) = a›.symm
      · rfl
  rw [zero] at out
  change (Avoids (e+1) 3 (tail (cantor (0:V) 0 + tail3 z)) ∨ Avoids (e+1) 5 (tail3 z)) at out
  rw [cantor_zero, zero_add] at out
  exact ⟨out,(cantorRight_le _).trans ((cantorRight_le _).trans (tail_le_counter bound)),small3⟩


end
end ZF159.Model
