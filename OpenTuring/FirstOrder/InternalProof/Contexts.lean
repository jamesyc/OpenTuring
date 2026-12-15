module
public import OpenTuring.FirstOrder.InternalProof.CutPolarity

/-! Internally finite context operations used by proof transformations. -/
@[expose] public section
namespace OpenTuring.FirstOrder.InternalProof
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable {L : Language} [L.Encodable] [L.LORDefinable]

namespace Contexts

theorem insert_comm (p q s : V) : insert p (insert q s) = insert q (insert p s) := by
  apply mem_ext
  intro x
  simp only [mem_bitInsert_iff]
  tauto

theorem insert_idem (p s : V) : insert p (insert p s) = insert p s := by
  apply mem_ext
  intro x
  simp only [mem_bitInsert_iff]
  tauto

theorem union_comm (s t : V) : s ∪ t = t ∪ s := by
  apply mem_ext
  intro x
  simp only [mem_cup_iff]
  tauto

theorem insert_union (p s t : V) : insert p s ∪ t = insert p (s ∪ t) := by
  apply mem_ext
  intro x
  simp only [mem_bitInsert_iff,mem_cup_iff]
  tauto

theorem union_insert (p s t : V) : s ∪ insert p t = insert p (s ∪ t) := by
  apply mem_ext
  intro x
  simp only [mem_bitInsert_iff,mem_cup_iff]
  tauto

theorem insert_subset {p s context : V} (sub : s ⊆ insert p context) (q : V) :
    insert q s ⊆ insert p (insert q context) := by
  intro x member
  rcases mem_bitInsert_iff.mp member with rfl | member
  · simp
  · rcases mem_bitInsert_iff.mp (sub member) with rfl | member
    · simp
    · exact mem_bitInsert_iff.mpr (Or.inr (mem_bitInsert_iff.mpr (Or.inr member)))

theorem shift_subset {p s context : V} (sub : s ⊆ insert p context) :
    setShift L s ⊆ insert (shift L p) (setShift L context) := by
  intro x member
  obtain ⟨q,hq,rfl⟩ := mem_setShift_iff.mp member
  rcases mem_bitInsert_iff.mp (sub hq) with rfl | member
  · simp
  · exact mem_bitInsert_iff.mpr (Or.inr (shift_mem_setShift member))

theorem member_of_ne {p s context x : V} (sub : s ⊆ insert p context)
    (member : x ∈ s) (different : x ≠ p) : x ∈ context := by
  exact (mem_bitInsert_iff.mp (sub member)).resolve_left different

theorem union_valid {s t : V} (left : IsFormulaSet L s) (right : IsFormulaSet L t) :
    IsFormulaSet L (s ∪ t) := IsFormulaSet.union.mpr ⟨left,right⟩

theorem insert_valid {p s : V} (formula : IsFormula L p) (context : IsFormulaSet L s) :
    IsFormulaSet L (insert p s) := IsFormulaSet.insert_iff.mpr ⟨formula,context⟩

theorem weaken_left {bound s t : V} (proof : DerivableBelow (∅ : Theory L) bound s)
    (formed : IsFormulaSet L t) : DerivableBelow (∅ : Theory L) bound (s ∪ t) :=
  DerivableBelow.weaken (union_valid proof.valid formed)
    (fun _ mem => mem_cup_iff.mpr (Or.inl mem)) proof

theorem weaken_right {bound s t : V} (proof : DerivableBelow (∅ : Theory L) bound t)
    (formed : IsFormulaSet L s) : DerivableBelow (∅ : Theory L) bound (s ∪ t) :=
  DerivableBelow.weaken (union_valid formed proof.valid)
    (fun _ mem => mem_cup_iff.mpr (Or.inr mem)) proof

/-- A logical identity survives replacement of one distinguished formula,
provided its dual has the required replacement derivation. -/
theorem replace_identity {bound s context distinguished replacement p : V}
    (source : IsFormulaSet L s) (target : IsFormulaSet L (insert replacement context))
    (formula : IsFormula L distinguished) (sub : s ⊆ insert distinguished context)
    (hp : p ∈ s) (hn : neg L p ∈ s)
    (close : neg L distinguished ∈ context →
      DerivableBelow (∅ : Theory L) bound (insert replacement context)) :
    DerivableBelow (∅ : Theory L) bound (insert replacement context) := by
  by_cases same : p = distinguished
  · subst p
    exact close (member_of_ne sub hn (neg_ne_self formula.isUFormula))
  by_cases dual : neg L p = distinguished
  · have eq : p = neg L distinguished := by
      rw [← dual,(source p hp).isUFormula.neg_neg]
    exact close (eq ▸ member_of_ne sub hp same)
  exact DerivableBelow.em target
    (mem_bitInsert_iff.mpr (Or.inr (member_of_ne sub hp same)))
    (mem_bitInsert_iff.mpr (Or.inr (member_of_ne sub hn dual)))

end Contexts
end OpenTuring.FirstOrder.InternalProof
