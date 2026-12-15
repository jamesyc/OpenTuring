module
public import OpenTuring.FirstOrder.InternalHerbrand.Expansion
public import OpenTuring.FirstOrder.InternalProof.SequentRules

/-! Rule-by-rule construction of an actual cut-free proof of a finite
quantifier-free expansion. Existential inferences are absorbed into the
instance certificates; the remaining inferences use the existing calculus. -/
@[expose] public section
namespace OpenTuring.FirstOrder.InternalHerbrand
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open InternalProof

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable {L : Language} [L.Encodable] [L.LORDefinable]

variable (L) in
/-- An expansion accompanied by an actual empty-theory cut-free proof. -/
def Expanded (source : V) : Prop :=
  ∃ result, Expansion L source result ∧ DerivableBelow (∅ : Theory L) 0 result

theorem expanded_defined : ℒₒᵣ-predicate (Expanded (V := V) L) := by
  let := expansion_defined (V := V) (L := L)
  let := derivableBelow_defined (V := V) (T := (∅ : Theory L))
  unfold Expanded
  definability

namespace Expanded

theorem identity {s p : V} (formed : IsFormula L p) (shape : IsQuantifierFree L p)
    (positive : p ∈ s) (negative : neg L p ∈ s) : Expanded L s := by
  have negShape := (quantifierFree_neg formed.isUFormula).mpr shape
  have expansion : Expansion L s (insert p ({neg L p} : V)) :=
    (Expansion.singleton negative formed.neg negShape).insert positive formed shape
  exact ⟨_,expansion,DerivableBelow.em (p := p) expansion.formed (by simp) (by simp)⟩

theorem verum {s : V} (principal : (^⊤ : V) ∈ s) : Expanded L s := by
  have expansion : Expansion L s ({^⊤} : V) :=
    Expansion.singleton principal (by simp) (by simp [IsQuantifierFree])
  exact ⟨_,expansion,DerivableBelow.verum expansion.formed (by simp)⟩

theorem conjunction {s p q : V} (formed : IsFormula L (p ^⋏ q))
    (hp : IsQuantifierFree L p) (hq : IsQuantifierFree L q)
    (principal : p ^⋏ q ∈ s) (left : Expanded L (insert p s))
    (right : Expanded L (insert q s)) : Expanded L s := by
  obtain ⟨left,el,pl⟩ := left
  obtain ⟨right,er,pr⟩ := right
  obtain ⟨fp,fq⟩ := IsSemiformula.and.mp formed
  let result := insert (p ^⋏ q) (bitRemove p left ∪ bitRemove q right)
  have expansion : Expansion L s result :=
    ((el.remove hp).union (er.remove hq)).insert principal formed
      ((quantifierFree_and fp.isUFormula fq.isUFormula).mpr ⟨hp,hq⟩)
  refine ⟨result,expansion,DerivableBelow.conjunction (p := p) (q := q)
    expansion.formed (by simp [result]) ?_ ?_⟩
  · apply DerivableBelow.weaken (by simp [fp,expansion.formed]) (proof := pl)
    intro x member
    by_cases same : x = p
    · simp [same]
    · simp [result,same,member]
  · apply DerivableBelow.weaken (by simp [fq,expansion.formed]) (proof := pr)
    intro x member
    by_cases same : x = q
    · simp [same]
    · simp [result,same,member]

theorem disjunction {s p q : V} (formed : IsFormula L (p ^⋎ q))
    (hp : IsQuantifierFree L p) (hq : IsQuantifierFree L q)
    (principal : p ^⋎ q ∈ s) (child : Expanded L (insert p (insert q s))) : Expanded L s := by
  obtain ⟨child,ec,pc⟩ := child
  obtain ⟨fp,fq⟩ := IsSemiformula.or.mp formed
  let result := insert (p ^⋎ q) (bitRemove q (bitRemove p child))
  have expansion : Expansion L s result :=
    ((ec.remove hp).remove hq).insert principal formed
      ((quantifierFree_or fp.isUFormula fq.isUFormula).mpr ⟨hp,hq⟩)
  refine ⟨result,expansion,DerivableBelow.disjunction (p := p) (q := q)
    expansion.formed (by simp [result]) ?_⟩
  apply DerivableBelow.weaken (by simp [fp,fq,expansion.formed]) (proof := pc)
  intro x member
  by_cases sameP : x = p
  · simp [sameP]
  · by_cases sameQ : x = q
    · simp [sameQ]
    · simp [result,sameP,sameQ,member]

theorem existential {s body term : V} (formed : IsSemiformula L 1 body)
    (typed : IsTerm L term) (principal : ^∃ body ∈ s)
    (child : Expanded L (insert (substs1 L term body) s)) : Expanded L s := by
  obtain ⟨result,expansion,proof⟩ := child
  exact ⟨result,expansion.existential principal formed typed,proof⟩

theorem weaken {s t : V} (h : Expanded L s) (sub : s ⊆ t) : Expanded L t := by
  obtain ⟨result,expansion,proof⟩ := h
  exact ⟨result,expansion.source_mono sub,proof⟩

theorem shift {s : V} (h : Expanded L s) : Expanded L (setShift L s) := by
  obtain ⟨result,expansion,proof⟩ := h
  exact ⟨setShift L result,expansion.shift,proof.shift⟩

end Expanded
end OpenTuring.FirstOrder.InternalHerbrand
