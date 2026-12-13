module
import OpenTuring.Verification.Worklist

open OpenTuring.Verification.Worklist

private def star : Nat → Option (List Nat)
  | 0 => some [1, 2, 3]
  | _ => some []

example : (inspect star 1 0).result = .exhausted [0] [1, 2, 3] 1 := rfl
example : (resume 3 (inspect star 1 0)).result = .closed [3, 2, 1, 0] 4 := by decide
example : (inspect (fun _ : Nat => none) 1 4).result = .missingRow 4 [] [] 1 := rfl
example : (inspect (fun x : Nat => some [x]) 1 0).result = .exhausted [0] [0] 1 := by decide
example : (inspect (fun x : Nat => some [x]) 2 0).result = .closed [0] 2 := by decide

example : (resume 3 (inspect star 1 0)).result.processed = 4 := by decide

-- A repaired missing row can be resumed only after agreement on visited rows.
private def partialStar : Nat → Option (List Nat)
  | 0 => some [1, 2, 3]
  | _ => none

private def repaired := (inspect partialStar 2 0).redecode (replacement := star) (by
  intro x hx
  have equal : x = 0 := by simpa [inspect, inspectMany, visitFrom, partialStar, Result.visited] using hx
  subst x
  rfl)

example : (resume 3 repaired).result = .closed [3, 2, 1, 0] 5 := by decide
example : ∀ x ∈ (resume 3 repaired).result.visited,
    ∃ children, star x = some children ∧ ∀ y ∈ children, y ∈ (resume 3 repaired).result.visited :=
  ((resume 3 repaired).closed (by decide)).1
