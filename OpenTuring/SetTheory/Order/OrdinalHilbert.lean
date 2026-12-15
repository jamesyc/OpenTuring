module
public import OpenTuring.SetTheory.Graphs.CardinalOperations
public import OpenTuring.SetTheory.Order.FiniteCardinal

/-! An infinite ordinal absorbs one additional point through a definable
shift on its natural-number part. -/
@[expose] public section

namespace OpenTuring.SetTheory.Order

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Graphs

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem ordinal_succ_cardEQ {a : V} (ordinal : IsOrdinal a) (infinite : (ω : V) ⊆ a) :
    SetTheory.succ a ≋ a := by
  classical
  let shift (x : V) := if x = a then ∅ else if x ∈ (ω : V) then SetTheory.succ x else x
  have innerDef : ℒₛₑₜ-function₁[V] (fun x : V => if x ∈ (ω : V) then SetTheory.succ x else x) :=
    conditional_definable (by definability) (by definability) (by definability)
  have defined : ℒₛₑₜ-function₁[V] shift :=
    conditional_definable (by definability) (by definability) innerDef
  have zeroIn : (∅ : V) ∈ a := infinite ∅ empty_mem_ω
  have shifted (x : V) (hx : x ∈ a) : shift x = if x ∈ (ω : V) then SetTheory.succ x else x := by
    simp only [shift, ne_of_mem hx, ite_false]
  have neverZero (x : V) (hx : x ∈ a) : shift x ≠ ∅ := by
    rw [shifted x hx]
    by_cases natural : x ∈ (ω : V)
    · rw [ite_eq_left natural]
      intro empty
      have present : x ∈ (∅ : V) := empty ▸ mem_succ_self x
      exact not_mem_empty present
    · simpa only [natural, ite_false] using
        (fun equal : x = (∅ : V) => natural (equal ▸ empty_mem_ω))
  have embedding : SetTheory.succ a ≤# a := by
    apply cardLE_of_definable shift defined
    · intro x hx
      rcases mem_succ_iff.mp hx with rfl | hx
      · simpa only [shift, ite_true] using zeroIn
      · rw [shifted x hx]
        by_cases natural : x ∈ (ω : V)
        · simpa only [natural, ite_true] using infinite _ (ω_succ_closed natural)
        · simpa only [natural, ite_false] using hx
    · intro x hx y hy equal
      rcases mem_succ_iff.mp hx with rfl | hx
      · rcases mem_succ_iff.mp hy with rfl | hy
        · rfl
        · have impossible : shift y = ∅ := by simpa only [shift, ite_true] using equal.symm
          exact (neverZero y hy impossible).elim
      · rcases mem_succ_iff.mp hy with rfl | hy
        · have impossible : shift x = ∅ := by simpa only [shift, ite_true] using equal
          exact (neverZero x hx impossible).elim
        · rw [shifted x hx, shifted y hy] at equal
          by_cases xNat : x ∈ (ω : V)
          · by_cases yNat : y ∈ (ω : V)
            · exact succ_inj.mp (by simpa only [xNat, yNat, ite_true] using equal)
            · have same : SetTheory.succ x = y := by
                simpa only [xNat, yNat, ite_true, ite_false] using equal
              exact (yNat (same ▸ ω_succ_closed xNat)).elim
          · by_cases yNat : y ∈ (ω : V)
            · have same : x = SetTheory.succ y := by
                simpa only [xNat, yNat, ite_true, ite_false] using equal
              exact (xNat (same.symm ▸ ω_succ_closed yNat)).elim
            · simpa only [xNat, yNat, ite_false] using equal
  exact ⟨embedding, cardLE_of_subset (by simp)⟩

theorem IsInitialOrdinal.successor_below {k : V} (initial : IsInitialOrdinal k)
    (infinite : (ω : V) ⊆ k) {a : V} (below : a ∈ k) : SetTheory.succ a ∈ k := by
  have aOrdinal := initial.1.of_mem below
  have included : SetTheory.succ a ⊆ k := by
    let _ := aOrdinal
    let _ := initial.1
    exact Ordinal.subset_succ_iff.mpr below
  rcases lt_or_eq_of_le (show aOrdinal.succ.toOrdinal ≤ initial.1.toOrdinal from included) with
    before | same
  · exact before
  · have sameValue : SetTheory.succ a = k := congrArg Ordinal.val same
    have aInfinite : (ω : V) ⊆ a := by
      intro n natural
      have succIn : SetTheory.succ n ∈ SetTheory.succ a :=
        sameValue.symm ▸ infinite _ (ω_succ_closed natural)
      rcases mem_succ_iff.mp succIn with atTop | lower
      · exact atTop ▸ mem_succ_self n
      · exact aOrdinal.toIsTransitive.mem_trans (mem_succ_self n) lower
    have smaller : k ≤# a := sameValue ▸ (ordinal_succ_cardEQ aOrdinal aInfinite).le
    exact (initial.no_injection_below below smaller).elim

end OpenTuring.SetTheory.Order
