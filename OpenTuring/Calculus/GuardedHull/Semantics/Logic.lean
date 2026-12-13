module
public import OpenTuring.Calculus.GuardedHull.Semantics.Evaluation

@[expose] public section
namespace OpenTuring.Calculus.GuardedHull.Native
open OpenTuring.Calculus.CGB2 OpenTuring.Calculus.CGB2.Semantics
open OpenTuring.Store (set)

variable {I : Interpretation}

theorem Valid.zero : Valid I 0 := by
  intro s
  rw [reads, decode_zero]
  exact id

theorem Valid.ne_one {n : Nat} (p : Valid I n) : n ≠ 1 := by
  rintro rfl
  have h := p (fun _ => ∅)
  rw [reads, decode_one] at h
  exact h

theorem Valid.mp {x y : Nat} (p : Valid I (cI x y)) (q : Valid I x) : Valid I y :=
  fun s => (read_imp I s x y).mp (p s) (q s)

theorem Valid.gen {x : Nat} (p : Valid I x) (d : Nat) : Valid I (cQ d x) :=
  fun s => (read_all I s d x).mpr fun _ => p _

theorem Valid.a7 (a d h u : Nat) : Valid I (cAxA7 a d h u) := by
  intro s
  simp only [cAxA7, read_imp]
  intro first second _
  exact Classical.byContradiction (fun miss => miss (second (first (fun v => (miss v).elim))))

open OpenTuring.Encoding.Pairing in
private theorem stable_below (I : Interpretation) (i : Nat) (stable : ∀ s v, I.contents (set s i v) = I.contents s)
    (n : Nat) (le : n ≤ i) (s : Assignment) (v : Universe) :
    reads I (set s i v) n ↔ reads I s n := by
  induction n using Nat.strongRecOn generalizing s with
  | ind n ih =>
    unfold reads
    by_cases small : n < 4
    · rw [decode_small small]
      rcases n with _ | ⟨_ | ⟨_ | ⟨_ | n⟩⟩⟩ <;> rfl
    have left : (Cantor.unpair ((n - 4) / 4)).1 < n := by
      have := Cantor.unpair_left_le ((n - 4) / 4)
      omega
    have right : (Cantor.unpair ((n - 4) / 4)).2 < n := by
      have := Cantor.unpair_right_le ((n - 4) / 4)
      omega
    have il := (lt_of_lt_of_le left le).ne
    have ir := (lt_of_lt_of_le right le).ne
    rw [decode, dite_eq_right small]
    split
    · exact imp_congr (ih _ right (by omega) s) (ih _ left (by omega) s)
    · simp only [evaluate, update_comm s il.symm]
      exact forall_congr' fun _ => ih _ right (by omega) _
    · simp only [evaluate, stable, OpenTuring.Store.get_set_other _ _ _ _ il,
        OpenTuring.Store.get_set_other _ _ _ _ ir]
    · simp only [evaluate, OpenTuring.Store.get_set_other _ _ _ _ il, OpenTuring.Store.get_set_other _ _ _ _ ir]

theorem read_self (I : Interpretation) (i : Nat) (s : Assignment) (v : Universe) :
    reads I (set s i v) i ↔ reads I s i := by
  rcases I.localAt i with stable | no
  · exact stable_below I i stable i le_rfl s v
  · exact iff_of_false (no _) (no _)

theorem Valid.distribution (a d h : Nat) : Valid I (Native.distribution a d h) := by
  intro s
  simp only [Native.distribution, Scheme.distribution, read_imp, read_all, read_false]
  intro first second
  apply Classical.byContradiction
  intro miss
  apply second
  intro v
  apply first v
  intro all
  exact (miss (by simpa only [update_twice, update_current] using all (s d))).elim

theorem Valid.congruence (a d h : Nat) : Valid I (Native.congruence a d h) := by
  intro s
  simp only [Native.congruence, Scheme.congruence, read_imp, read_mem, read_ne]
  intro p e
  exact p (by rw [e]; exact id) (by rw [e]; exact id) e

theorem Valid.vacuity {a d h : Nat} (ad : a ≠ d) (ah : a ≠ h) :
    Valid I (Native.vacuity a d h) := by
  intro s
  simp only [Native.vacuity, Scheme.vacuity, read_imp, read_mem, read_all,
    read_self, OpenTuring.Store.get_set_other _ _ _ _ (Ne.symm ad),
    OpenTuring.Store.get_set_other _ _ _ _ (Ne.symm ah)]
  intro p v ha
  rcases I.localAt a with stable | no
  · rw [stable]; exact p ha
  · exact (no s ha).elim

end OpenTuring.Calculus.GuardedHull.Native
