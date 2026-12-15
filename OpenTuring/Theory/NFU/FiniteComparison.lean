module
public import OpenTuring.Theory.NFU.FiniteInduction

/-! Internal injection comparison under the denial of adjunction Infinity.
The proof uses the derived stratified finite induction and handles a
memberless source without any extensionality assertion for urelements. -/
@[expose] public section
namespace OpenTuring.Theory.NFU
open OpenTuring.SetTheory.Arithmetic
open OpenTuring.SetTheory.Membership
open NF (Definable HomogeneousGraphs)

namespace SetModel
variable {V : Type u} {S : V → Prop} {E : V → V → Prop} [Nonempty V]
variable (model : SetModel S E)
include model

theorem comparable_of_not_infinity (denied : ¬AdjunctionInfinity E) (a b : V) :
    Injects E a b ∨ Injects E b a := by
  let graphs := model.homogeneousGraphs
  have defined : Definable E (fun _ : Fin 1 => 0)
      (fun args => ∀ b, Injects E (args 0) b ∨ Injects E b (args 0)) :=
    ((Definable.injects (types := fun _ : Fin 2 => 0) 1 0 rfl).or
      (Definable.injects 0 1 rfl)).all_first
  have base : ∀ empty, Empty E empty → ∀ b, Injects E empty b ∨ Injects E b empty :=
    fun _ emptySpec b => .inl (graphs.injects_empty emptySpec b)
  exact model.finite_induction_of_not_infinity denied defined base graphs.comparable_adjoin a b

end SetModel
end OpenTuring.Theory.NFU
