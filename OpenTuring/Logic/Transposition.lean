module

public import Std

/-! A transposition on an arbitrary decidable equality type. -/
@[expose] public section
namespace OpenTuring.Logic.Transposition
variable {α : Type u} [DecidableEq α]

def apply (a b x : α) : α := if x = a then b else if x = b then a else x

@[simp] theorem first (a b : α) : apply a b a = b := by simp [apply]
@[simp] theorem second (a b : α) : apply a b b = a := by
  by_cases same : b = a <;> simp [apply, same]

theorem unchanged {a b x : α} (first : x ≠ a) (second : x ≠ b) : apply a b x = x := by
  simp [apply, first, second]

@[simp] theorem involutive (a b x : α) : apply a b (apply a b x) = x := by
  by_cases left : x = a
  · subst x; simp
  · by_cases right : x = b
    · subst x; simp
    · rw [unchanged left right, unchanged left right]

theorem injective {a b x y : α} (same : apply a b x = apply a b y) : x = y := by
  have h := congrArg (apply a b) same
  simpa only [involutive] using h

end OpenTuring.Logic.Transposition
