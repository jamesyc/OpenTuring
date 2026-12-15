module
public import OpenTuring.SetTheory.Order.OrderType

/-! Extend an actual internal ordinal order-isomorphism by one new greatest
point. The new graph is the existing one-point function extension. -/
@[expose] public section
namespace OpenTuring.SquareRepresentation.SquareContext
open OpenTuring.Calculus.RelationEquations
open OpenTuring.SetTheory.Membership
open OpenTuring.SetTheory.Arithmetic
variable {A : Type u} {V : Type v} {M : Algebra A} (N : SquareContext M V)

theorem orderTypeWitness_empty : N.OrderTypeWitness N.mem N.empty N.empty N.empty := by
  have noValue (x y : V) : ¬At N.mem N.empty x y := by
    rintro ⟨p,member,_⟩
    exact N.empty_mem p member
  refine ⟨N.ordinal_empty,
    ⟨fun x member => (N.empty_mem x member).elim,
      fun p member => (N.empty_mem p member).elim⟩,?_,?_⟩
  · intro y
    exact ⟨fun member => (N.empty_mem y member).elim,
      fun ⟨x,value⟩ => (noValue x y value).elim⟩
  · intro x y k l value _
    exact (noValue x k value).elim

theorem orderTypeWitness_append {n sample gamma f : V}
    (witness : N.OrderTypeWitness N.mem sample n f)
    (gammaOrdinal : Ordinal N.mem gamma)
    (above : ∀x, N.mem x sample → N.mem x gamma) :
    N.OrderTypeWitness N.mem (N.succDomain sample gamma) (N.succ n)
      (N.adjoinValue f gamma n) := by
  have absent : ¬N.mem gamma sample := fun member => gammaOrdinal.not_mem_self (above gamma member)
  have function := N.function_adjoinValue (v := n) witness.functionOn absent
  have values := N.at_adjoinValue f gamma n
  have oldInDomain {x k : V} (value : At N.mem f x k) : N.mem x sample :=
    SetRecursion.at_domain witness.functionOn value
  have oldInRange {x k : V} (value : At N.mem f x k) : N.mem k n :=
    (witness.onto k).mpr ⟨x,value⟩
  refine ⟨N.ordinal_succ witness.ordinal,function,?_,?_⟩
  · intro k
    constructor
    · intro member
      rcases (N.mem_succ n k).mp member with old | same
      · obtain ⟨x,value⟩ := (witness.onto k).mp old
        exact ⟨x,(values x k).mpr (Or.inl value)⟩
      · exact ⟨gamma,(values gamma k).mpr (Or.inr ⟨rfl,same⟩)⟩
    · rintro ⟨x,value⟩
      rcases (values x k).mp value with old | pair
      · exact (N.mem_succ n k).mpr (Or.inl (oldInRange old))
      · exact (N.mem_succ n k).mpr (Or.inr pair.2)
  · intro x y k l first second
    rcases (values x k).mp first with oldFirst | newFirst
    · rcases (values y l).mp second with oldSecond | newSecond
      · exact witness.order x y k l oldFirst oldSecond
      · obtain ⟨sameY,sameL⟩ := newSecond
        subst y
        subst l
        exact ⟨fun _ => oldInRange oldFirst,fun _ => above x (oldInDomain oldFirst)⟩
    · obtain ⟨sameX,sameK⟩ := newFirst
      subst x
      subst k
      rcases (values y l).mp second with oldSecond | newSecond
      · have below := above y (oldInDomain oldSecond)
        have inRange := oldInRange oldSecond
        exact ⟨fun reverse => (gammaOrdinal.not_mem_self
          (gammaOrdinal.transitive y below gamma reverse)).elim,
          fun reverse => (witness.ordinal.not_mem_self
            (witness.ordinal.transitive l inRange n reverse)).elim⟩
      · obtain ⟨sameY,sameL⟩ := newSecond
        subst y
        subst l
        exact ⟨fun bad => (gammaOrdinal.not_mem_self bad).elim,
          fun bad => (witness.ordinal.not_mem_self bad).elim⟩

end OpenTuring.SquareRepresentation.SquareContext
