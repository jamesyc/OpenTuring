module
public import OpenTuring.Arithmetic.SetArithmetic
public import OpenTuring.SetTheory.Recursion.OmegaSets

open OpenTuring.Logic.Membership
@[expose] public section

open OpenTuring

namespace OpenTuring.Logic.FirstOrder.Expanded

open OpenTuring.SquareRepresentation

variable {V : Type} {E G : V → V → Prop} {base : Prop} [GuardedArithmeticBase E base]
variable {laws : GuardedArithmeticModel E G base} {inhabited : Nonempty V}
variable (D : OmegaDomain laws inhabited)

/-- Induction on the model's natural numbers for a set formula whose
parameters can include the truth table or other objects outside omega. -/
theorem OmegaDomain.setOrderInduction (params : List V) (anchor : V)
    (P : D.Points → Prop) {pred : (Nat → V) → Prop}
    (described : (laws.squareContext inhabited).square.Definable (params.length+2) pred)
    (meaning : ∀ a : D.Points, pred (parameterEnv params a.val anchor) ↔ P a)
    (step : ∀ a, (∀ b, E b.val a.val → P b) → P a) :
    ∀ a, P a := by
  classical
  let N := laws.squareContext inhabited
  have ordinal := N.omega_ordinal D.specification
  obtain ⟨bad,membership⟩ := N.separate params described.not D.omega anchor
  have badSpec (a : D.Points) : N.mem a.val bad ↔ ¬P a := by
    rw [membership a.val]
    change (E a.val D.omega ∧ ¬pred (parameterEnv params a.val anchor)) ↔ _
    rw [meaning a]
    exact ⟨And.right,fun h => ⟨a.property,h⟩⟩
  intro a
  by_contra no
  have subset : OpenTuring.SetTheory.Membership.Subset N.mem bad D.omega := fun x hx => ((membership x).mp hx).1
  obtain ⟨least,inBad,minimal⟩ := ordinal.exists_least subset ⟨a.val,(badSpec a).mpr no⟩
  let point : D.Points := ⟨least,subset _ inBad⟩
  apply (badSpec point).mp inBad
  apply step point
  intro b before
  by_contra h
  have bBad := (badSpec b).mpr h
  rcases minimal b.val bBad with eq | after
  · subst least
    exact ordinal.ordered.irrefl b.val b.property before
  · exact OpenTuring.SetTheory.Membership.WellOrderOn.asymm ordinal.ordered point.property b.property after before

end OpenTuring.Logic.FirstOrder.Expanded
