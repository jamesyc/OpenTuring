module
public import OpenTuring.SetTheory.Rank.OrdinalCases
public import OpenTuring.SetTheory.Coding.FiniteFormulaEncoding
public import Foundation.FirstOrder.SetTheory.BST.BST
public import OpenTuring.SetTheory.Coding.AssignmentCode
public import OpenTuring.FirstOrder.MembershipFragment
public import OpenTuring.Store
public import OpenTuring.FirstOrder.MembershipElementarity
public import OpenTuring.SetTheory.Rank.CodedElementarity
public import OpenTuring.SetTheory.Rank.CodedNaturals

@[expose] public section

open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory
namespace OpenTuring.SetTheory.RankStatement
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Coding.AssignmentCode OpenTuring.SetTheory.Coding.SetAssignments


variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
local notation "E" => (fun (x y : V) => x ∈ y)


private def largestFormula : OpenTuring.FirstOrder.MembershipFragment.Formula 1 :=
  .universal (.universal (.imp (.mem 0 1) (.mem 0 2)))

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
private theorem eval_largest {D : V} (trans : IsTransitive D) (p : Domain E D) :
    largestFormula.eval (fun (x y : Domain E D) => E x.val y.val) ![p] ↔
      ∀ x ∈ D, x ⊆ p.val := by
  simp only [largestFormula, OpenTuring.FirstOrder.MembershipFragment.Formula.eval_universal, OpenTuring.FirstOrder.MembershipFragment.Formula.eval]
  change (∀ x y : Domain E D, y.val ∈ x.val → y.val ∈ p.val) ↔ _
  constructor
  · intro h x hx y hy
    exact h ⟨x, hx⟩ ⟨y, trans.transitive x hx y hy⟩ hy
  · intro h x y hy
    exact h x.val x.property y.val hy

theorem largest_fixed {D : V} (trans : IsTransitive D) {f : Domain E D → Domain E D}
    (elementary : OpenTuring.FirstOrder.MembershipFragment.Elementary (fun x y => E x.val y.val) f) (p : Domain E D)
    (largest : ∀ x ∈ D, x ⊆ p.val) : f p = p := by
  have old := (eval_largest trans p).mpr largest
  have vals : f ∘ (![p] : Fin 1 → Domain E D) = ![f p] := by
    funext i
    have only : i = 0 := Subsingleton.elim _ _
    subst i
    rfl
  have preserved := (elementary largestFormula ![p]).mp old
  rw [vals] at preserved
  have new := (eval_largest trans (f p)).mp preserved
  exact Subtype.ext (subset_antisymm (largest _ (f p).property) (new _ p.property))

end OpenTuring.SetTheory.RankStatement
