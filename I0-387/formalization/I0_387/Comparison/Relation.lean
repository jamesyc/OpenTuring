module
public import I0_387.Comparison.Rows

@[expose] public section
namespace I0_387.Comparison
open SourceControl OpenTuring.RegisterMachine.Observable OpenTuring.Verification

def roots : List (Nat × Nat) := [(1,0), (77,44)]

def nodes := IndexedSuccessors.nodes roots sourceCount edges

def R (x : Nat × Nat) : Prop := x ∈ nodes

private theorem matchPair_sound {i : Nat} {x : Nat × Nat} (h : matchPair i x = true) :
    ∃ j < sourceCount, successors sourceStep physicalStep x = edges j := by
  obtain ⟨bound,source,phys⟩ := Bool.and_eq_true_iff.mp h |>.imp id Bool.and_eq_true_iff.mp
  exact ⟨i, of_decide_eq_true bound, by simp only [edges, successors, ← beq_iff_eq.mp source, agrees_sound phys]⟩

theorem closed (allValid : Interval ok 0 sourceCount) : Closed sourceStep physicalStep R := by
  intro x hx
  refine IndexedSuccessors.closed (roots := roots) (row := edges)
    (step := successors sourceStep physicalStep)
    (accept := fun i side => matchPair (child i side)) allValid ?_ ?_ hx
  · intro start member
    simp only [roots, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact matchPair_sound (i := 0) (by decide +kernel)
    · exact matchPair_sound (i := entryIndex) (by decide +kernel)
  · exact fun _ _ _ h => matchPair_sound h

theorem joined : R (77,44) :=
  List.mem_append.mpr (.inl (by simp [roots]))

end I0_387.Comparison
