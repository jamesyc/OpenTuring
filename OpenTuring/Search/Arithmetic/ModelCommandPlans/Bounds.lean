module

public import OpenTuring.Search.Arithmetic.ModelCommandPlans

/-! Residual bounds for internally traversed Cantor command plans. -/

@[expose] public section
namespace OpenTuring.Search.ProofCommands.ModelPlans

open _root_.FirstOrder _root_.FirstOrder.Language
open OpenTuring.FirstOrder OpenTuring.Arithmetic.Model

variable {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA)
variable {gain : A → A} (dg : DefinableFun1 A gain)
include hPA dg

theorem remainder_le (height word : A) : leA A (remainder hPA dg height word) word := by
  have dp : Definable1 A (fun word => ∀ height, leA A (remainder hPA dg height word) word) := by
    apply FiniteDefinable.all
    exact definable_le.app₂ ((remainder_defined hPA dg).app₂ (.proj 1) (.proj 0)) (.proj 0)
  have bounded : ∀ word, ∀ height, leA A (remainder hPA dg height word) word := by
    refine pa_strong_induction hPA dp ?_
    intro word ih height
    by_cases wordNe : word = zeroA A
    · rw [remainder_stopped hPA dg (Or.inr wordNe)]
      exact pa_le_refl hPA word
    by_cases heightNe : height = zeroA A
    · rw [remainder_stopped hPA dg (Or.inl heightNe)]
      exact pa_le_refl hPA word
    rw [remainder_running hPA dg heightNe wordNe]
    exact pa_le_trans hPA (ih _ (unread_lt hPA wordNe) _) (unread_le hPA word)
  exact bounded word height

theorem remainder_le_unread {height : A} (heightNe : height ≠ zeroA A) (word : A) :
    leA A (remainder hPA dg height word) (unread word) := by
  by_cases wordNe : word = zeroA A
  · subst word
    rw [remainder_stopped hPA dg (Or.inr rfl), unread, pa_sndC_zero hPA]
    exact pa_zero_le hPA _
  · rw [remainder_running hPA dg heightNe wordNe]
    exact remainder_le hPA dg _ _

/-- A word shorter than the available stack cannot leave a nonzero residual. -/
theorem remainder_zero_of_room {height word : A} (room : ltA A word height) :
    remainder hPA dg height word = zeroA A := by
  have dp : Definable1 A (fun word => ∀ height, ltA A word height →
      remainder hPA dg height word = zeroA A) := by
    apply FiniteDefinable.all
    exact (definable_lt.app₂ (.proj 0) (.proj 1)).imp
      (((remainder_defined hPA dg).app₂ (.proj 1) (.proj 0)).eq (.const (zeroA A)))
  have all : ∀ word, ∀ height, ltA A word height → remainder hPA dg height word = zeroA A := by
    refine pa_strong_induction hPA dp ?_
    intro word ih height room
    by_cases wordNe : word = zeroA A
    · rw [remainder_stopped hPA dg (Or.inr wordNe), wordNe]
    rcases pa_cases hPA height with rfl | ⟨height, rfl⟩
    · exact (pa_not_lt_zero hPA _ room).elim
    rw [remainder_running hPA dg ((basicLaws_of_model hPA).succ_ne_zero _) wordNe]
    apply ih _ (unread_lt hPA wordNe)
    classical
    by_cases pop : fstC A word = zeroA A ∨ fstC A word = ofNatA A 1
    · rw [heightAfter, ite_eq_left pop, pa_sub_succ_one hPA]
      exact pa_lt_of_lt_of_le hPA (unread_lt hPA wordNe) ((pa_lt_succ_iff_le hPA).mp room)
    · rw [heightAfter, ite_eq_right pop]
      exact pa_lt_of_lt_of_le hPA (pa_lt_trans hPA (unread_lt hPA wordNe) room)
        (pa_le_add_self_right ..)
  exact all word height room

theorem remainder_zero_of_tag
    (growth : ∀ rank, leA A (succA A rank) (gain rank)) (word : A)
    (large : leA A (addA A (unread word) (ofNatA A 2)) (fstC A word)) :
    remainder hPA dg (ofNatA A 1) word = zeroA A := by
  have lower : ltA A (ofNatA A 1) (fstC A word) := pa_lt_of_lt_of_le hPA
    ((pa_ofNat_lt_iff hPA).mpr (by decide : 1 < 2))
    (pa_le_trans hPA (pa_le_add_self_left hPA (unread word) (ofNatA A 2)) large)
  have notZero : fstC A word ≠ zeroA A := fun same =>
    pa_not_lt_zero hPA _ (same ▸ lower)
  have notOne : fstC A word ≠ ofNatA A 1 := fun same =>
    pa_lt_irrefl hPA _ (same ▸ lower)
  have wordNe : word ≠ zeroA A := by
    intro same
    apply notZero
    rw [same, pa_fstC_zero hPA]
  obtain ⟨rank, tag⟩ : ∃ rank, fstC A word = succA A (succA A rank) := by
    rcases pa_cases hPA (fstC A word) with zero | ⟨pred, first⟩
    · exact (notZero zero).elim
    rcases pa_cases hPA pred with zero | ⟨rank, last⟩
    · exact (notOne (by rw [first, zero]; rfl)).elim
    · exact ⟨rank, by rw [first, last]⟩
  have tailBound : leA A (unread word) rank := by
    obtain ⟨difference, equation⟩ := large
    rw [tag, pa_add_comm hPA (unread word) (ofNatA A 2), pa_add_assoc hPA] at equation
    simp only [pa_ofNat_succ, pa_ofNat_zero, pa_succ_add hPA, pa_zero_add hPA] at equation
    exact ⟨difference, (basicLaws_of_model hPA).succ_inj
      ((basicLaws_of_model hPA).succ_inj equation)⟩
  have oneNe : ofNatA A 1 ≠ zeroA A := by
    simpa only [pa_ofNat_succ, pa_ofNat_zero] using
      (basicLaws_of_model hPA).succ_ne_zero (zeroA A)
  rw [remainder_running hPA dg oneNe wordNe]
  apply remainder_zero_of_room hPA dg
  classical
  rw [heightAfter, ite_eq_right (fun disj => disj.elim notZero notOne), tag,
    pa_sub_succ_one hPA, pa_sub_succ_one hPA]
  exact pa_lt_of_lt_of_le hPA
    (pa_lt_of_lt_of_le hPA
      ((pa_lt_succ_iff_le hPA).mpr tailBound) (growth rank))
    (pa_le_add_self_left hPA (ofNatA A 1) (gain rank))

end OpenTuring.Search.ProofCommands.ModelPlans
