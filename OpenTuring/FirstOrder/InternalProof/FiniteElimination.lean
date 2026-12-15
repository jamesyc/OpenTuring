module
public import OpenTuring.Arithmetic.FullInduction
public import Foundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.Proof.Typed

/-! Eliminate all formulas of an internally finite sequent by actual cuts.
The induction is over its arithmetic HFS code; it does not enumerate the
sequent by an external finite list. The conditional form gathers a family
of implication proofs into a proof denying their common premise. -/
@[expose] public section
namespace OpenTuring.FirstOrder.InternalProof
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable {L : Language} [L.Encodable] [L.LORDefinable]
variable {T : Theory L} [T.Δ₁]

theorem finite_eliminate {s context : V} (proof : Derivable T (s ∪ context))
    (negative : ∀ q ∈ s, Derivable T (insert (neg L q) context)) : Derivable T context := by
  have predicate : ℒₒᵣ-predicate (fun s : V => Derivable T (s ∪ context) →
      (∀ q ∈ s, Derivable T (insert (neg L q) context)) → Derivable T context) := by
    definability
  refine OpenTuring.ArithmeticModel.order_induction predicate (fun s ih proof negative => ?_) s proof negative
  by_cases empty : s = ∅
  · simpa only [empty,union_empty_eq_left] using proof
  have some : ∃ q : V, q ∈ s := by
    by_contra none
    have absent : ∀ q : V, q ∉ s := by simpa only [not_exists] using none
    exact empty (mem_ext (fun q => by simp [absent q]))
  obtain ⟨q,member⟩ := some
  have formed := IsFormulaSet.union.mp proof.isFormulaSet
  have remaining : IsFormulaSet L (bitRemove q s ∪ context) :=
    IsFormulaSet.union.mpr ⟨fun x member => formed.1 x ((mem_bitRemove_iff.mp member).2),formed.2⟩
  have without : Derivable T (bitRemove q s ∪ context) := by
    apply Derivable.cut q
    · apply Derivable.wk (by simp [remaining,formed.1 q member]) ?_ proof
      intro x inside
      rcases mem_cup_iff.mp inside with ins | inc
      · by_cases same : x = q
        · exact mem_bitInsert_iff.mpr (.inl same)
        · exact mem_bitInsert_iff.mpr (.inr (mem_cup_iff.mpr (.inl (mem_bitRemove_iff.mpr ⟨same,ins⟩))))
      · exact mem_bitInsert_iff.mpr (.inr (mem_cup_iff.mpr (.inr inc)))
    · apply Derivable.wk (by simp [remaining,(formed.1 q member).neg]) ?_ (negative q member)
      intro x inside
      rcases mem_bitInsert_iff.mp inside with same | inc
      · exact mem_bitInsert_iff.mpr (.inl same)
      · exact mem_bitInsert_iff.mpr (.inr (mem_cup_iff.mpr (.inr inc)))
  exact ih (bitRemove q s) (bitRemove_lt_of_mem member) without
    (fun q inside => negative q ((mem_bitRemove_iff.mp inside).2))

theorem split_disjunction {left right : V} (hl : IsFormula L left) (hr : IsFormula L right)
    (proof : Provable T (left ^⋎ right)) : Derivable T ({left,right} : V) := by
  apply Derivable.cut (left ^⋎ right)
  · apply Derivable.wk (by simp [hl,hr]) ?_ proof.toDerivable
    intro x inside
    exact mem_bitInsert_iff.mpr (.inl (by
      simpa only [mem_bitInsert_iff,not_mem_empty,or_false] using inside))
  · rw [neg_or hl.isUFormula hr.isUFormula]
    apply Derivable.and
    · exact Derivable.em (by simp [hl,hr]) left (by simp) (by simp)
    · exact Derivable.em (by simp [hl,hr]) right (by simp) (by simp)

theorem conditional_eliminate {s : V} (condition : Bootstrapping.Formula V L)
    (proof : Derivable T s)
    (negative : ∀ q : Bootstrapping.Formula V L, q.val ∈ s →
      T.internalize V ⊢ condition 🡒 ∼q) : T.internalize V ⊢ ∼condition := by
  have withContext : Derivable T (s ∪ {neg L condition.val}) :=
    Derivable.wk (by simp [proof.isFormulaSet,condition.isSemiformula_zero.neg])
      (by intro q member; exact mem_cup_iff.mpr (.inl member)) proof
  have result : Derivable T ({neg L condition.val} : V) := finite_eliminate withContext (by
    intro q member
    let formula : Bootstrapping.Formula V L := ⟨q,by simpa using proof.isFormulaSet q member⟩
    have implication := toProvable (negative formula member)
    have pair := split_disjunction condition.isSemiformula_zero.neg formula.isSemiformula_zero.neg implication
    exact Derivable.ofSetEq (by intro x; simp only [mem_bitInsert_iff,mem_singleton_iff]; tauto) pair)
  apply Provable.toTProvable
  exact result

theorem logical_derivable {s : V} (proof : Derivable (∅ : Theory L) s) : Derivable T s :=
  proof.of_ss (by
    intro q impossible
    change V ⊧/![q] (⊥ : Semisentence ℒₒᵣ 1) at impossible
    simpa using impossible)

end OpenTuring.FirstOrder.InternalProof
