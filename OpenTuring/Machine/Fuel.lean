module

public import OpenTuring.Machine.PartialRun

@[expose] public section

namespace OpenTuring.PartialRun

variable {State : Type u} (next : State → Option State) (stop : State → Bool)

/-- Search the initial state and each successful successor up to the transition bound. -/
def searchWithin : Nat → State → Option State
  | 0, start => if stop start then some start else none
  | fuel + 1, start =>
    if stop start then some start else (next start).bind (searchWithin fuel)

/-- Search up to the transition bound, beginning at the first successful successor. -/
def searchAfterFirst : Nat → State → Option State
  | 0, _ => none
  | fuel + 1, start => (next start).bind (searchWithin next stop fuel)

theorem searchWithin_sound {fuel : Nat} {start finish : State}
    (found : searchWithin next stop fuel start = some finish) :
    ∃ n ≤ fuel, advance next start n = some finish ∧ stop finish = true := by
  induction fuel generalizing start with
  | zero =>
    by_cases hit : stop start = true
    · have eq := Option.some.inj (by simpa [searchWithin, hit] using found)
      subst finish
      exact ⟨0, Nat.le_refl _, rfl, hit⟩
    · simp [searchWithin, hit] at found
  | succ fuel ih =>
    by_cases hit : stop start = true
    · have eq := Option.some.inj (by simpa [searchWithin, hit] using found)
      subst finish
      exact ⟨0, Nat.zero_le _, rfl, hit⟩
    · simp only [searchWithin, ite_eq_right hit] at found
      obtain ⟨middle, first, rest⟩ := Option.bind_eq_some_iff.mp found
      obtain ⟨n, bound, ran, done⟩ := ih rest
      exact ⟨n + 1, Nat.succ_le_succ bound, by rw [advance_succ_left, first]; exact ran, done⟩

theorem searchAfterFirst_sound {fuel : Nat} {start finish : State}
    (found : searchAfterFirst next stop fuel start = some finish) :
    ∃ n, 0 < n ∧ n ≤ fuel ∧ advance next start n = some finish ∧ stop finish = true := by
  cases fuel with
  | zero => simp [searchAfterFirst] at found
  | succ fuel =>
    obtain ⟨middle, first, rest⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨n, bound, ran, hit⟩ := searchWithin_sound next stop rest
    exact ⟨n + 1, Nat.zero_lt_succ _, Nat.succ_le_succ bound,
      by rw [advance_succ_left, first]; exact ran, hit⟩

end OpenTuring.PartialRun
