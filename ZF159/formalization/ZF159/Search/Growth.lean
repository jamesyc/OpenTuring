module
public import ZF159.Search.Dispatch
public import OpenTuring.Encoding.Pairing.Cursor

@[expose] public section
namespace ZF159
open OpenTuring.Encoding.Pairing.Cursor
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open OpenTuring.Internal OpenTuring.ArithmeticModel
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]

noncomputable section
open scoped Classical

theorem axiom_cursor_bound (f : Frame V) (a : V) :
    diagonalEnd (f.axiomNext a).cursor ≤ cantor (a+1+1) f.cursor := by
  unfold Frame.axiomNext
  dsimp only
  let r := cantorRight (cantorRight f.cursor)
  let h := f.hypothesis + cantorLeft (cantorRight f.cursor)
  split
  · let y := if h = a then a else 0
    change diagonalEnd (cantorRight (diagonalEnd y + r)) ≤ _
    rcases zero_or_succ r with hr | ⟨n,hr⟩
    · rw [hr, add_zero, cantorRight_pair]
      apply le_of_lt
      apply cantor_diagonal_lt
      have le : y ≤ a := by unfold y; split <;> simp
      exact lt_of_le_of_lt (by simpa only [zero_add] using le)
        ((lt_add_of_pos_right a (by simp : (0:V) < 1)).trans
          (lt_add_of_pos_right _ (by simp : (0:V) < 1)) |>.trans_le
          (by simp : a+1+1 ≤ a+1+1 + f.cursor))
    · have pos : 0 < r := by rw [hr]; simp
      exact (diagonalEnd_mono (right_after_diagonalEnd_lt y r pos).le).trans
        ((diagonalEnd_right_le _).trans ((cantorRight_le _).trans (le_cantor_right _ _)))
  · exact (diagonalEnd_right_le _).trans ((cantorRight_le _).trans (le_cantor_right _ _))

theorem B3_le (x : V) (four : 4 ≤ x) : cantor 3 x ≤ diagonalEnd (diagonalEnd x) := by
  apply le_of_lt
  apply cantor_diagonal_lt
  have h : 3 < x := lt_of_lt_of_le (Nat.cast_lt.mpr (by decide : 3 < 4)) four
  rw [zero_add]
  exact (add_lt_add_left h x).trans_le (twice_le_diagonalEnd x)

end
end ZF159
