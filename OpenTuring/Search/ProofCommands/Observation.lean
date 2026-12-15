module

public import OpenTuring.Search.ProofCommands

/-! Exact observation timing for finite command runs. A pop observes the
incoming cache; a bottom value exposed by the final pop is not observed by
that same pop. This interface is independent of the row system and alarm.+-/

@[expose] public section
namespace OpenTuring.Search.ProofCommands

variable (rows : Rows) (imp : Nat → Nat → Nat)

theorem not_hit_nil (goal : Nat) (s : State) : ¬Hit rows imp goal s [] := by
  rintro ⟨front, suffix, immediate, eq, _⟩
  have lengths := congrArg List.length eq
  simp only [List.length_nil, List.length_append, List.length_cons] at lengths
  omega

theorem hit_cons_iff (goal : Nat) (s : State) (command : Command) (word : Word) :
    Hit rows imp goal s (command :: word) ↔
      (∃ immediate, command = .pop immediate ∧ s.cache = goal) ∨
      Hit rows imp goal (step rows imp s command) word := by
  constructor
  · rintro ⟨front, suffix, immediate, eq, observes⟩
    cases front with
    | nil =>
      have first : command = .pop immediate := (List.cons.inj eq).1
      exact Or.inl ⟨immediate, first, observes⟩
    | cons first front =>
      have parts : command = first ∧ word = front ++ .pop immediate :: suffix :=
        List.cons.inj eq
      obtain ⟨same, tailEq⟩ := parts
      subst first
      exact Or.inr ⟨front, suffix, immediate, tailEq, observes⟩
  · rintro (⟨immediate, rfl, observes⟩ | ⟨front, suffix, immediate, eq, observes⟩)
    · exact ⟨[], word, immediate, rfl, observes⟩
    · exact ⟨command :: front, suffix, immediate, by rw [eq]; rfl, observes⟩

/-- Drain a list of non-alarm cache entries. The final exposed value can be
the alarm, since no further observation is included in this finite word. -/
theorem not_hit_pops_feed (goal top next : Nat) (front suffix : List Nat)
    (safe : ∀ x ∈ front, x ≠ goal) :
    ¬Hit rows imp goal (feed top (front ++ next :: suffix)) (pops front.length) := by
  induction front with
  | nil => exact not_hit_nil rows imp goal _
  | cons first front induction =>
    rw [List.length_cons, pops, List.replicate_succ, hit_cons_iff]
    rintro (⟨immediate, _, observes⟩ | tail)
    · exact safe first List.mem_cons_self observes
    · apply induction (fun x member => safe x (List.mem_cons_of_mem first member))
      exact tail

end OpenTuring.Search.ProofCommands
