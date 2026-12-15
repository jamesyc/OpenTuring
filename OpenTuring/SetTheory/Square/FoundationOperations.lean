module
public import OpenTuring.SetTheory.Square.FoundationSyntax
public import OpenTuring.SetTheory.Membership.Ordinal
public import Foundation.FirstOrder.SetTheory.Ordinal
public import Foundation.FirstOrder.SetTheory.ZF.ZF
public import OpenTuring.SetTheory.Arithmetic.SetPrimitives

/-! Agreement of the existing square-context operations with Foundation's
operations on the same membership structure. These adapters identify actual
sets by extensionality and do not add operations to either model interface. -/
@[expose] public section
namespace OpenTuring.SquareRepresentation.SquareContext
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.Calculus.RelationEquations
variable {A : Type u} {V : Type} {M : Algebra A} (N : SquareContext M V)
variable [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable (membership : ∀x y : V, N.mem x y ↔ x ∈ y)
include membership

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
theorem foundation_ordinal_of_internal {a : V}
    (ordinal : OpenTuring.SetTheory.Membership.Ordinal N.mem a) : IsOrdinal a where
  transitive x hx y hy := (membership y a).mp
    (ordinal.transitive x ((membership x a).mpr hx) y ((membership y x).mpr hy))
  trichotomy x hx y hy := by
    rcases ordinal.ordered.compare x y ((membership x a).mpr hx) ((membership y a).mpr hy)
      with before | same | after
    · exact Or.inl ((membership x y).mp before)
    · exact Or.inr (Or.inl same)
    · exact Or.inr (Or.inr ((membership y x).mp after))

theorem internal_ordinal_of_foundation {a : V} (ordinal : IsOrdinal a) :
    OpenTuring.SetTheory.Membership.Ordinal N.mem a := by
  let := ordinal
  have transitive {b : V} (hb : IsOrdinal b) :
      OpenTuring.SetTheory.Membership.Transitive N.mem b := by
    intro x hx y hy
    exact (membership y b).mpr
      (hb.transitive x ((membership x b).mp hx) y ((membership y x).mp hy))
  refine ⟨transitive ordinal,?_,?_,?_,?_,?_⟩
  · intro x member
    exact transitive (IsOrdinal.of_mem ((membership x a).mp member))
  · intro x _ loop
    exact mem_irrefl x ((membership x x).mp loop)
  · intro x y z _ _ zIn before after
    exact transitive (IsOrdinal.of_mem ((membership z a).mp zIn)) y after x before
  · intro x y xIn yIn
    rcases ordinal.trichotomy x ((membership x a).mp xIn) y ((membership y a).mp yIn)
      with before | same | after
    · exact Or.inl ((membership x y).mpr before)
    · exact Or.inr (Or.inl same)
    · exact Or.inr (Or.inr ((membership y x).mpr after))
  · intro subset included populated
    obtain ⟨x,member⟩ := populated
    let : IsNonempty subset := ⟨x,(membership x subset).mp member⟩
    obtain ⟨least,inside,minimal⟩ := SetTheory.foundation subset
    have leastMember := (membership least subset).mpr inside
    refine ⟨least,leastMember,?_⟩
    intro y yIn
    rcases ordinal.trichotomy least ((membership least a).mp (included least leastMember))
      y ((membership y a).mp (included y yIn)) with before | same | after
    · exact Or.inr ((membership least y).mpr before)
    · exact Or.inl same
    · exact (minimal y ((membership y subset).mp yIn) after).elim

theorem foundation_at_iff (f x y : V) :
    OpenTuring.SetTheory.Arithmetic.At N.mem f x y ↔ (⟨x,y⟩ₖ : V) ∈ f := by
  have same : N.mem = (fun x y : V => x ∈ y) :=
    funext fun x => funext fun y => propext (membership x y)
  rw [same]
  exact OpenTuring.SetTheory.Arithmetic.at_iff f x y

theorem foundation_functionOn_iff (f domain : V) :
    OpenTuring.SetTheory.Arithmetic.FunctionOn N.mem f domain ↔ IsFunction f ∧ SetTheory.domain f = domain := by
  have same : N.mem = (fun x y : V => x ∈ y) :=
    funext fun x => funext fun y => propext (membership x y)
  rw [same]
  exact OpenTuring.SetTheory.Arithmetic.functionOn_iff f domain

theorem foundation_empty_eq : N.empty = (∅ : V) := by
  apply mem_ext_iff.mpr
  intro x
  have absent : ¬x ∈ N.empty := fun member => N.empty_mem x ((membership x N.empty).mpr member)
  simp [absent]

theorem foundation_pair_eq (x y : V) : N.operations.pairs.pair x y = ({x,y} : V) := by
  apply mem_ext_iff.mpr
  intro z
  apply (membership z _).symm.trans
  apply (OpenTuring.SetTheory.Membership.Pairing.mem_pair N.operations.pairs x y z).trans
  simp

theorem foundation_union_eq (a : V) : N.operations.unionSet.union a = (⋃ˢ a) := by
  apply mem_ext_iff.mpr
  intro x
  apply (membership x _).symm.trans
  apply (N.operations.unionSet.mem_union a x).trans
  exact (exists_congr fun y => and_congr (membership y a) (membership x y)).trans mem_sUnion_iff.symm

end OpenTuring.SquareRepresentation.SquareContext
