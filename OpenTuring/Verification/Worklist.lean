module
public import Std

/-! Kernel-reducible closure checks for small, partially decoded graphs. -/
@[expose] public section
namespace OpenTuring.Verification.Worklist

universe u

variable {α : Type u} [DecidableEq α]

/-- Diagnostics retain the visited set and unfinished frontier so a caller can
report a decoding error or resume a search with a larger budget. -/
inductive Result (α : Type u) where
  | closed (visited : List α) (processed : Nat)
  | missingRow (node : α) (visited pending : List α) (processed : Nat)
  | exhausted (visited pending : List α) (processed : Nat)
  deriving Repr, DecidableEq

def Result.isClosed : Result α → Bool
  | .closed _ _ => true
  | _ => false

/-- Number of queue entries removed, including duplicates and missing rows. -/
def Result.processed : Result α → Nat
  | .closed _ count | .missingRow _ _ _ count | .exhausted _ _ count => count

/-- Continue a worklist with an existing cumulative removal count. -/
def visitFrom (next : α → Option (List α)) : Nat → Nat → List α → List α → Result α
  | _, processed, seen, [] => .closed seen processed
  | 0, processed, seen, pending@(_ :: _) => .exhausted seen pending processed
  | fuel + 1, processed, seen, x :: rest =>
    if x ∈ seen then visitFrom next fuel (processed + 1) seen rest else
    match next x with
    | none => .missingRow x seen rest (processed + 1)
    | some children => visitFrom next fuel (processed + 1) (x :: seen) (children ++ rest)

/-- Nodes whose rows have already been read. -/
def Result.visited : Result α → List α
  | .closed seen _ | .missingRow _ seen _ _ | .exhausted seen _ _ => seen

/-- All unfinished work, including the row that failed to decode. -/
def Result.pending : Result α → List α
  | .closed _ _ => []
  | .missingRow node _ rest _ => node :: rest
  | .exhausted _ pending _ => pending

/-- Every edge from a visited node is either visited or still pending. -/
def Ready (next : α → Option (List α)) (seen pending : List α) : Prop :=
  ∀ x ∈ seen, ∃ cs, next x = some cs ∧ ∀ y ∈ cs, y ∈ seen ∨ y ∈ pending

theorem visitFrom_valid {next : α → Option (List α)} {roots : List α}
    {fuel processed : Nat} {seen pending : List α}
    (ready : Ready next seen pending)
    (contains : ∀ x ∈ roots, x ∈ seen ∨ x ∈ pending) :
    Ready next (visitFrom next fuel processed seen pending).visited
      (visitFrom next fuel processed seen pending).pending ∧
    ∀ x ∈ roots, x ∈ (visitFrom next fuel processed seen pending).visited ∨
      x ∈ (visitFrom next fuel processed seen pending).pending := by
  induction fuel generalizing processed seen pending with
  | zero =>
    cases pending <;> exact ⟨ready, contains⟩
  | succ fuel ih =>
    cases pending with
    | nil => exact ⟨ready, contains⟩
    | cons x rest =>
      by_cases old : x ∈ seen
      · have keep (y : α) : y ∈ seen ∨ y ∈ x :: rest → y ∈ seen ∨ y ∈ rest := by
          simp only [List.mem_cons]; grind
        simp only [visitFrom, ite_eq_left old]
        apply ih
        · exact fun z hz => (ready z hz).imp fun _ ⟨row, edges⟩ =>
            ⟨row, fun y hy => keep y (edges y hy)⟩
        · exact fun y hy => keep y (contains y hy)
      · cases row : next x with
        | none =>
          simpa only [visitFrom, ite_eq_right old, row, Result.visited, Result.pending] using
            And.intro ready contains
        | some cs =>
          have keep (y : α) : y ∈ seen ∨ y ∈ x :: rest → y ∈ x :: seen ∨ y ∈ cs ++ rest := by
            simp only [List.mem_cons, List.mem_append]; grind
          simp only [visitFrom, ite_eq_right old, row]
          apply ih
          · intro z hz
            rcases List.mem_cons.mp hz with rfl | prev
            · exact ⟨cs, row, fun y hy => .inr (List.mem_append_left _ hy)⟩
            · obtain ⟨ns, eq, edges⟩ := ready z prev
              exact ⟨ns, eq, fun y hy => keep y (edges y hy)⟩
          · exact fun y hy => keep y (contains y hy)

/-- A resumable exploration is tied to its decoder and initial roots. Its
invariant prevents a caller-supplied visited list from bypassing unread rows. -/
structure Exploration (next : α → Option (List α)) (roots : List α) where
  result : Result α
  ready : Ready next result.visited result.pending
  contains : ∀ x ∈ roots, x ∈ result.visited ∨ x ∈ result.pending

/-- Inspect a finite collection of roots. Fuel counts queue removals, including
duplicates. Empty work succeeds even with zero fuel. -/
def inspectMany (next : α → Option (List α)) (fuel : Nat) (roots : List α) :
    Exploration next roots where
  result := visitFrom next fuel 0 [] roots
  ready := (visitFrom_valid (roots := roots) (by simp [Ready]) (by simp)).1
  contains := (visitFrom_valid (roots := roots) (by simp [Ready]) (by simp)).2

/-- Inspect every reachable node, distinguishing fuel exhaustion from a missing row. -/
def inspect (next : α → Option (List α)) (fuel : Nat) (start : α) :
    Exploration next [start] := inspectMany next fuel [start]

/-- Continue the saved frontier using the same decoder and cumulative work count. -/
def resume {next : α → Option (List α)} {roots : List α} (fuel : Nat)
    (search : Exploration next roots) : Exploration next roots where
  result := visitFrom next fuel search.result.processed search.result.visited search.result.pending
  ready := (visitFrom_valid search.ready search.contains).1
  contains := (visitFrom_valid search.ready search.contains).2

/-- Change a partial decoder only after proving that every already visited row
is unchanged. Unvisited and missing rows may be filled in freely. -/
def Exploration.redecode {next replacement : α → Option (List α)} {roots : List α}
    (search : Exploration next roots)
    (agrees : ∀ x ∈ search.result.visited, replacement x = next x) :
    Exploration replacement roots where
  result := search.result
  ready := by
    intro x hx
    obtain ⟨children, row, edges⟩ := search.ready x hx
    exact ⟨children, (agrees x hx).trans row, edges⟩
  contains := search.contains

omit [DecidableEq α] in
/-- Closure after any number of resumptions certifies the actual visited list. -/
theorem Exploration.closed {next : α → Option (List α)} {roots : List α}
    (search : Exploration next roots) (ok : search.result.isClosed = true) :
    (∀ x ∈ search.result.visited, ∃ cs, next x = some cs ∧
      ∀ y ∈ cs, y ∈ search.result.visited) ∧
    ∀ x ∈ roots, x ∈ search.result.visited := by
  have empty : search.result.pending = [] := by
    cases h : search.result <;> simp_all [Result.isClosed, Result.pending]
  simpa only [Ready, empty, List.not_mem_nil, or_false] using
    And.intro search.ready search.contains

/-- The Boolean projection is convenient for kernel-reducible closure checks. -/
def check (next : α → Option (List α)) (fuel : Nat) (start : α) : Bool :=
  (inspect next fuel start).result.isClosed

/-- A successful check supplies a finite closed relation containing the initial node. -/
theorem check_sound {next : α → Option (List α)} {fuel start} (ok : check next fuel start = true) :
    ∃ nodes : List α, (∀ x ∈ nodes, ∃ cs, next x = some cs ∧ ∀ y ∈ cs, y ∈ nodes) ∧ start ∈ nodes := by
  obtain ⟨closed, contains⟩ := (inspect next fuel start).closed ok
  exact ⟨(inspect next fuel start).result.visited, closed, contains start (by simp)⟩

end OpenTuring.Verification.Worklist
