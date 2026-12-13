module
public import OpenTuring.Calculus.GuardedHull.Semantics.Logic
public import OpenTuring.SetTheory.Hulls.Witness

@[expose] public section
namespace OpenTuring.Calculus.GuardedHull.Native
open OpenTuring.Calculus.CGB2 OpenTuring.Calculus.CGB2.Semantics
open OpenTuring.Store (set)
open OpenTuring.SetTheory.Hulls (witnessHullFor Covers)
variable {I : Interpretation}

private def relation (s : Nat → Universe) (a d h : Nat) (u v : Universe) :=
  ¬reads I (set (set s h u) d v) a

private theorem drop (I : Interpretation) (s : Nat → Universe) (a d : Nat) (ad : a ≠ d) (c v : Universe) :
    reads I (set (set s a c) d v) a ↔ reads I (set s d v) a := by
  rw [update_comm s ad]
  exact read_self I _ _ _

private theorem matrix (I : Interpretation) (s : Nat → Universe) {a d h : Nat} (ad : a ≠ d) (ah : a ≠ h)
    (c z u v : Universe) :
    reads I (set (set (set (set s a c) d z) h u) d v) a ↔ reads I (set (set s h u) d v) a := by
  by_cases e : h = d
  · subst h
    rw [update_twice, update_twice, update_twice, drop I s a d ad]
  · rw [update_comm (set s a c) (Ne.symm e), update_twice, update_comm s ah, drop I _ a d ad]

private theorem coverage {s : Nat → Universe} {a d : Nat} (ad : a ≠ d)
    {R : Universe → Universe → Prop} {C x : Universe}
    (hc : s a = I.encode C) (law : ∀ v, R x v ↔ ¬reads I (set s d v) a)
    (cov : Covers (fun u v => u ∈ v) R C x) : reads I s (Scheme.cover cI cQ cM a d) := by
  simp only [Scheme.cover, read_all, read_imp, read_mem, update_twice,
    OpenTuring.Store.get_set, OpenTuring.Store.get_set_other _ _ _ _ ad, hc, I.repr]
  intro v all
  apply Classical.byContradiction
  intro miss
  obtain ⟨w, hw, bad⟩ := cov ⟨v, (law v).mpr miss⟩
  exact (law w).mp bad (all w (fun no => (no hw).elim))

theorem Valid.gate {a d h : Nat} (ad : a ≠ d) (ah : a ≠ h) : Valid I (Native.gate a d h) := by
  intro s
  let R := relation (I := I) s a d h
  obtain ⟨C, seed, cl⟩ := witnessHullFor I.next R (s h)
  simp only [Native.gate, Scheme.gate, Scheme.core, read_imp, read_all, read_ne,
    read_mem, read_false, update_twice]
  intro denied
  apply denied (I.encode C) (s h)
  · intro z no hz
    rw [OpenTuring.Store.get_set] at hz
    obtain ⟨⟨u, hu⟩, bound⟩ := cl z (by simpa [OpenTuring.Store.set, ad, I.repr] using hz)
    by_cases dh : d = h
    · subst h
      apply hu
      rw [update_twice]
      have aux := no z (by
        intro w _
        apply coverage (I := I) ad (R := R) (x := s d) (C := C) _ _ seed
        · simp [OpenTuring.Store.set, ad]
        · intro v
          unfold R relation
          rw [update_twice, update_twice, update_twice, drop I s a d ad])
      rw [update_twice] at aux
      exact (drop I s a d ad (I.encode C) z).mp aux
    · apply hu
      have aux := no u (by
        intro w sub
        apply coverage (I := I) ad (R := R) (x := w) (C := C)
        · simp [OpenTuring.Store.set, ad, ah]
        · intro v
          unfold R relation
          rw [matrix I s ad ah]
        · apply bound w
          simp only [OpenTuring.Store.get_set, OpenTuring.Store.get_set_other _ _ _ _ dh,
            OpenTuring.Store.get_set_other _ _ _ _ (Ne.symm ad),
            OpenTuring.Store.get_set_other _ _ _ _ (Ne.symm ah)] at sub
          refine I.bound (fun y => set (set (set (set s a (I.encode C)) d z) h w) a y) w z ?_
          exact fun y hy => Classical.byContradiction fun hn => sub y hn hy)
      rw [update_comm (set s a (I.encode C)) dh, update_comm s ah] at aux
      exact (drop I _ a d ad (I.encode C) z).mp aux
  · apply coverage (I := I) ad (R := R) (x := s h) (C := C) _ _ seed
    · simp [OpenTuring.Store.set, ad]
    · intro v
      unfold R relation
      rw [update_current, update_twice, drop I s a d ad]
  · by_cases dh : h = d <;> simp [OpenTuring.Store.set, dh, Ne.symm ah]

/-- Validity of the original guarded bundle follows from the split entries. -/
theorem Valid.bundled {a d h : Nat} (ad : a ≠ d) (ah : a ≠ h) :
    Valid I (Native.bundled a d h) := by
  intro s
  change reads I s (cI (cI (Native.congruence a d h)
    (cI (Native.vacuity a d h) (Native.core a d h))) cF)
  have bad : reads I s (cI (Native.core a d h) cF) := Valid.gate ad ah s
  simp only [read_imp] at bad ⊢
  exact fun e => bad (e (Valid.congruence a d h s) (Valid.vacuity ad ah s))

end OpenTuring.Calculus.GuardedHull.Native
