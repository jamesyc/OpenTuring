module
public import OpenTuring.SetTheory.Classes.TransitiveClassGraphs
public import OpenTuring.SetTheory.Classes.PreparationSyntax
public import OpenTuring.SetTheory.Membership.FoundationGraphs

/-! Read actual inner-model coloring graphs in an ambient preparation.
The homogeneous sets and represented admission class remain ambient; the
sample, graph and output objects are transported by the transitive inclusion. -/
@[expose] public section
namespace OpenTuring.SquareRepresentation.SquareContext
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.Calculus.RelationEquations
open OpenTuring.SetTheory.Classes

variable {A : Type u} {V : Type} {M : Algebra A} (N : SquareContext M V)
variable [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {P : V → Prop} [TransitiveClass P] [Nonempty (Subtype P)] [(Subtype P)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable (membership : ∀ x y : V, N.mem x y ↔ x ∈ y)
include membership
local notation "Point" => Subtype P

theorem transitiveClass_graphFunction {graph : Point} (function : IsFunction graph) :
    N.GraphFunction graph.val := by
  have inner : graph ∈ SetTheory.range graph ^ SetTheory.domain graph := isFunction_iff.mp function
  have outer := (TransitiveClass.function_iff graph (SetTheory.domain graph) (SetTheory.range graph)).mp inner
  refine ⟨(SetTheory.domain graph).val,?_⟩
  have same : N.mem = (fun x y : V => x ∈ y) :=
    funext fun x => funext fun y => propext (membership x y)
  rw [same]
  exact (OpenTuring.SetTheory.Arithmetic.functionOn_iff graph.val (SetTheory.domain graph).val).mpr
    ⟨IsFunction.of_mem outer,domain_eq_of_mem_function outer⟩

theorem transitiveClass_at_iff (graph source target : Point) :
    OpenTuring.SetTheory.Arithmetic.At N.mem graph.val source.val target.val ↔
      (⟨source,target⟩ₖ : Point) ∈ graph := by
  have same : N.mem = (fun x y : V => x ∈ y) :=
    funext fun x => funext fun y => propext (membership x y)
  rw [same]
  exact (OpenTuring.SetTheory.Arithmetic.at_iff graph.val source.val target.val).trans
    (TransitiveClass.entry_iff graph source target).symm

theorem transitiveClass_finiteHomogeneity_values
    {length palette graph left right first second : Point} {homogeneous : V}
    (constant : N.FiniteHomogeneity length.val palette.val graph.val homogeneous)
    (leftSub : OpenTuring.SetTheory.Membership.Subset N.mem left.val homogeneous)
    (rightSub : OpenTuring.SetTheory.Membership.Subset N.mem right.val homogeneous)
    (leftSize : N.OrderType N.mem left.val length.val)
    (rightSize : N.OrderType N.mem right.val length.val)
    (leftEntry : (⟨left,first⟩ₖ : Point) ∈ graph) (leftColor : first ∈ palette)
    (rightEntry : (⟨right,second⟩ₖ : Point) ∈ graph) (rightColor : second ∈ palette) :
    first = second := by
  apply Subtype.val_injective
  exact constant left.val right.val first.val second.val leftSub leftSize rightSub rightSize
    ((N.transitiveClass_at_iff membership graph left first).mpr leftEntry)
    ((membership first.val palette.val).mpr leftColor)
    ((N.transitiveClass_at_iff membership graph right second).mpr rightEntry)
    ((membership second.val palette.val).mpr rightColor)

theorem transitiveClass_admittedHomogeneity_entries
    {admission : A} {length level graph left right first second : Point} {homogeneous : V}
    (constant : N.AdmittedHomogeneity admission length.val level.val graph.val homogeneous)
    (leftSub : OpenTuring.SetTheory.Membership.Subset N.mem left.val homogeneous)
    (rightSub : OpenTuring.SetTheory.Membership.Subset N.mem right.val homogeneous)
    (leftSize : N.OrderType N.mem left.val length.val)
    (rightSize : N.OrderType N.mem right.val length.val)
    (leftEntry : (⟨left,first⟩ₖ : Point) ∈ graph)
    (rightEntry : (⟨right,second⟩ₖ : Point) ∈ graph)
    (entry : Point) (admitted : N.square.rel admission level.val entry.val) :
    entry ∈ first ↔ entry ∈ second :=
  (membership entry.val first.val).symm.trans
    ((constant left.val right.val first.val second.val leftSub leftSize rightSub rightSize
      ((N.transitiveClass_at_iff membership graph left first).mpr leftEntry)
      ((N.transitiveClass_at_iff membership graph right second).mpr rightEntry)
      entry.val admitted).trans (membership entry.val second.val))

end OpenTuring.SquareRepresentation.SquareContext
