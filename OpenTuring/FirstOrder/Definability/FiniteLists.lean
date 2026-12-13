/- Adapted from cited upstream arithmetic simulation proofs. See OpenTuring/NOTICE.md.
Copyright (c) 2026 Google LLC. Released under Apache 2.0; see OpenTuring/NOTICE.md.
-/
module
public import OpenTuring.FirstOrder.Definability

/-! Closure under finite list quantification, for any language and any finite arity. -/

@[expose] public section
namespace OpenTuring.FirstOrder.FiniteDefinable
open _root_.FirstOrder _root_.FirstOrder.Language
variable {L : Language} {A : Type*} [L.Structure A] {n : ℕ}

theorem exists_mem {α : Type*} (xs : List α) {P : α → (Fin n → A) → Prop}
    (hP : ∀ a ∈ xs, FiniteDefinable L A (P a)) :
    FiniteDefinable L A (fun v => ∃ a ∈ xs, P a v) := by
  induction xs with
  | nil => exact equiv (fun _ => by simp) (const False)
  | cons a as ih =>
    exact equiv (fun _ => by simp) ((hP a (by simp)).or (ih (fun b hb => hP b (by simp [hb]))))

theorem forall_mem {α : Type*} (xs : List α) {P : α → (Fin n → A) → Prop}
    (hP : ∀ a ∈ xs, FiniteDefinable L A (P a)) :
    FiniteDefinable L A (fun v => ∀ a ∈ xs, P a v) := by
  induction xs with
  | nil => exact equiv (fun _ => by simp) (const True)
  | cons a as ih =>
    exact equiv (fun _ => by simp) ((hP a (by simp)).and (ih (fun b hb => hP b (by simp [hb]))))

end OpenTuring.FirstOrder.FiniteDefinable
