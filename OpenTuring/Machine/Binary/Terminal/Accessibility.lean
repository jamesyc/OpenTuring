module

public import OpenTuring.Machine.Binary.Terminal.Transition
public import Std

/-! Control graph accessibility allows either read symbol at each step.
It does not imply that any particular tape realizes a graph path. -/

@[expose] public section
namespace OpenTuring.Machine.Binary.Terminal.TM
variable {n : Nat} (m : TM n) (start : Fin n)

inductive GraphAccessible : Option (Fin n) → Prop where
  | start : GraphAccessible (some start)
  | edge {q : Fin n} (b : Bool) (h : GraphAccessible (some q)) :
      GraphAccessible (m.trans q b).next

/-- The final bit is reserved for the terminal label. -/
def graphIndex (q : Option (Fin n)) := q.elim n Fin.val

private theorem bit_inj {x y : Option (Fin n)} (h : graphIndex x = graphIndex y) : x = y := by
  cases x <;> cases y <;> simp [graphIndex] at * <;> omega

/-- A finite depth-first walk. Only a newly marked working state adds work. -/
def graphVisit : Nat → List (Option (Fin n)) → Nat → Nat
  | 0, _, seen | _ + 1, [], seen => seen
  | k + 1, q :: rest, seen =>
    if seen.testBit (graphIndex q) then graphVisit k rest seen
    else
      let todo := match q with
        | none => rest
        | some s => (m.trans s false).next :: (m.trans s true).next :: rest
      graphVisit k todo (seen ||| 2 ^ graphIndex q)

private theorem visit_sound (k : Nat) (todo : List (Option (Fin n))) (seen : Nat)
    (work : ∀ q ∈ todo, m.GraphAccessible start q)
    (marked : ∀ q, seen.testBit (graphIndex q) → m.GraphAccessible start q) :
    ∀ q, (graphVisit m k todo seen).testBit (graphIndex q) → m.GraphAccessible start q := by
  induction k generalizing todo seen with
  | zero => exact marked
  | succ k ih =>
    cases todo with
    | nil => exact marked
    | cons q rest =>
      have reached := work q (.head _)
      have tail : ∀ p ∈ rest, m.GraphAccessible start p := fun p h => work p (.tail _ h)
      simp only [graphVisit]
      split
      · exact ih rest seen tail marked
      · apply ih
        · cases q with
          | none => exact tail
          | some s =>
            simp only [List.forall_mem_cons]
            exact ⟨.edge false reached, .edge true reached, tail⟩
        · intro p h
          rw [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq] at h
          exact h.elim (marked p) (fun e => bit_inj e ▸ reached)

/-- Every discovered bit witnesses a valid path. The initial item and two
outgoing edges per working state suffice; soundness requires no fuel hypothesis. -/
def graphMask := graphVisit m (2 * n + 1) [some start] 0

theorem accessible_of_bit (q : Option (Fin n))
    (h : (m.graphMask start).testBit (graphIndex q)) :
    m.GraphAccessible start q := by
  apply visit_sound m start (2 * n + 1) [some start] 0 _ _ q
  · exact h
  · simp only [List.forall_mem_singleton]
    exact .start
  · simp

/-- One bounded check verifies all working states and the halt label. -/
theorem all_accessible_of_mask (h : ∀ i : Fin (n + 1), (m.graphMask start).testBit i.val) :
    ∀ q, m.GraphAccessible start q := by
  intro q
  apply m.accessible_of_bit start q
  exact h ⟨graphIndex q, by cases q <;> simp [graphIndex] <;> omega⟩

end OpenTuring.Machine.Binary.Terminal.TM
