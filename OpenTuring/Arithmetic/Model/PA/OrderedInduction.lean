module
public import OpenTuring.Arithmetic.Model.PA.OrderedCarrier
public import OpenTuring.Arithmetic.Model.Curried

/-! Induction on the ordered view requires the same arithmetic definability
witness as induction on the underlying PA model. -/
@[expose] public section
namespace OpenTuring.Arithmetic.Model.OrderedCarrier
open _root_.FirstOrder _root_.FirstOrder.Language
variable {A : Type*} [L_arith.Structure A] [Fact (A ⊨ PA)]

theorem definableInduction {P : OrderedCarrier A → Prop}
    (defined : Definable1 A (fun x => P ⟨x⟩))
    (zero : P 0) (step : ∀ x, P x → P (x+1)) : ∀ x, P x := by
  intro x
  apply Definable1.induction model defined zero _ x.raw
  intro y hy
  have same : (⟨succA A y⟩ : OrderedCarrier A) = ⟨y⟩+1 :=
    eq_of_raw_eq (raw_succ ⟨y⟩).symm
  rw [same]
  exact step ⟨y⟩ hy

end OpenTuring.Arithmetic.Model.OrderedCarrier
