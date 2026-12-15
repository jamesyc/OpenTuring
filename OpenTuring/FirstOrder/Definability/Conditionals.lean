module

public import OpenTuring.FirstOrder.Definability

/-! Definable case distinction at arbitrary finite arity. -/

@[expose] public section
namespace OpenTuring.FirstOrder.FiniteDefinableFunction
open _root_.FirstOrder _root_.FirstOrder.Language

variable {L : Language} {A : Type*} [L.Structure A] {n : Nat}

theorem conditional {p : (Fin n → A) → Prop} [DecidablePred p]
    {f g : (Fin n → A) → A} (condition : FiniteDefinable L A p)
    (yes : FiniteDefinableFunction L A f) (no : FiniteDefinableFunction L A g) :
    FiniteDefinableFunction L A (fun xs => if p xs then f xs else g xs) := by
  have lifted : FiniteDefinable L A (fun xs : Fin (n + 1) → A => p (Fin.init xs)) :=
    condition.reindex Fin.castSucc
  exact FiniteDefinable.equiv
    (fun xs => by by_cases h : p (Fin.init xs) <;> simp only [h, ite_true, ite_false,
      true_and, false_and, not_true_eq_false, not_false_eq_true, false_or, or_false])
    ((lifted.and yes).or (lifted.not.and no))

end OpenTuring.FirstOrder.FiniteDefinableFunction
