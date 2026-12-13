module
public import OpenTuring.Calculus.RelationEquations.ClassAlgebra

open OpenTuring.Logic.Membership

/-! The definable-minimum condition used by class-relation models. -/
@[expose] public section

namespace OpenTuring.Logic.FirstOrder.Expanded

variable {V : Type v}

/-- The global order has minima on nonempty definable classes. Minima of
arbitrary external subsets of a nonstandard model are not required. -/
structure ClassMinimum (E G : V → V → Prop) : Prop where
  asymmetric : ∀ x y, G x y → ¬ G y x
  least : ∀ r, Binary E G r → ∀ x, (∃ y, r x y) →
    ∃ y, r x y ∧ ∀ z, r x z → y = z ∨ G y z

namespace Binary

variable {E G : V → V → Prop} {r : V → V → Prop}

def leastRelation (G r : V → V → Prop) (x y : V) : Prop :=
  r x y ∧ ∀ z, r x z → y = z ∨ G y z

theorem least_def (described : Binary E G r) : Binary E G (leastRelation G r) := by
  let rel : ClassRelation E G := ⟨r,described⟩
  let x := Argument.variable (Name := V) 0
  let y := Argument.variable (Name := V) 1
  let z := Argument.variable (Name := V) 2
  let body : Formula V := .all (.imp (rel.reference y x)
    (.or (.eq z x) (.order z x)))
  have scope : Bound (rel.reference x y) 2 := rel.reference_bound (Nat.zero_lt_succ 1)
    (Nat.succ_lt_succ (Nat.zero_lt_succ 0))
  have bodyScope : Bound body 2 := by
    refine ⟨rel.reference_bound (Nat.succ_lt_succ (Nat.zero_lt_succ 1)) (Nat.zero_lt_succ 2),?_⟩
    simp [Bound,Argument.bound,x,z]
  refine ⟨.and (rel.reference x y) body,⟨scope,bodyScope⟩,fun env => ?_⟩
  refine and_congr (rel.reference_eval _ _ _) ?_
  apply forall_congr'
  intro v
  exact imp_congr (rel.reference_eval _ _ _) Iff.rfl

theorem least_functional (minimum : ClassMinimum E G) {a b c : V}
    (left : leastRelation G r a b) (right : leastRelation G r a c) : b = c := by
  rcases left.2 c right.1 with same | order
  · exact same
  · rcases right.2 b left.1 with same | reverse
    · exact same.symm
    · exact (minimum.asymmetric b c order reverse).elim

end Binary
end OpenTuring.Logic.FirstOrder.Expanded
