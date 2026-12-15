module
public import OpenTuring.FirstOrder.InternalHerbrand.Instances

/-! Finite sequents of certified quantifier-free instances, with the exact
context operations needed by cut-free existential-prefix extraction. -/
@[expose] public section
namespace OpenTuring.FirstOrder.InternalHerbrand
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
variable {L : Language} [L.Encodable] [L.LORDefinable]

variable (L) in
def PrefixSequent (s : V) : Prop := ∀ p ∈ s, IsExistentialPrefix L p

variable (L) in
def Expansion (source result : V) : Prop :=
  ∀ q ∈ result, ∃ p ∈ source, Instance L p q

theorem prefixSequent_defined : ℒₒᵣ-predicate (PrefixSequent (V := V) L) := by
  let := existentialPrefix_defined (V := V) (L := L)
  unfold PrefixSequent
  definability

theorem expansion_defined : ℒₒᵣ-relation (Expansion (V := V) L) := by
  let := instance_defined (V := V) (L := L)
  unfold Expansion
  definability

namespace PrefixSequent

theorem mono {s t : V} (h : PrefixSequent L t) (sub : s ⊆ t) : PrefixSequent L s :=
  fun p hp => h p (sub hp)

theorem insert {s p : V} (h : PrefixSequent L s) (hp : IsExistentialPrefix L p) :
    PrefixSequent L (Insert.insert p s) := by
  intro q member
  rcases mem_bitInsert_iff.mp member with rfl | member
  · exact hp
  · exact h q member

theorem of_shift {s : V} (formed : IsFormulaSet L s)
    (h : PrefixSequent L (setShift L s)) : PrefixSequent L s := by
  intro p hp
  exact (existentialPrefix_shift (formed p hp).isUFormula).mp
    (h _ (shift_mem_setShift hp))

end PrefixSequent

namespace Expansion

theorem formed {s result : V} (h : Expansion L s result) : IsFormulaSet L result := by
  intro q member
  obtain ⟨_,_,inst⟩ := h q member
  exact inst.conclusion_formed

theorem quantifierFree {s result : V} (h : Expansion L s result) :
    ∀ q ∈ result, IsQuantifierFree L q := by
  intro q member
  obtain ⟨_,_,inst⟩ := h q member
  exact inst.conclusion_quantifierFree

theorem source_mono {s t result : V} (h : Expansion L s result) (sub : s ⊆ t) :
    Expansion L t result := by
  intro q member
  obtain ⟨p,mem,inst⟩ := h q member
  exact ⟨p,sub mem,inst⟩

theorem result_mono {s result smaller : V} (h : Expansion L s result)
    (sub : smaller ⊆ result) : Expansion L s smaller := fun q member => h q (sub member)

theorem singleton {s p : V} (member : p ∈ s) (formed : IsFormula L p)
    (shape : IsQuantifierFree L p) : Expansion L s ({p} : V) := by
  intro q mem
  have : q = p := by simpa using mem
  subst q
  exact ⟨p,member,Instance.refl formed shape⟩

theorem union {s left right : V} (hl : Expansion L s left) (hr : Expansion L s right) :
    Expansion L s (left ∪ right) := by
  intro q mem
  rcases mem_cup_iff.mp mem with mem | mem
  · exact hl q mem
  · exact hr q mem

theorem insert {s result p : V} (h : Expansion L s result)
    (member : p ∈ s) (formed : IsFormula L p) (shape : IsQuantifierFree L p) :
    Expansion L s (Insert.insert p result) := by
  intro q mem
  rcases mem_bitInsert_iff.mp mem with rfl | mem
  · exact ⟨q,member,Instance.refl formed shape⟩
  · exact h q mem

/-- Removing a newly introduced quantifier-free formula removes every
instance whose only source was that new formula. -/
theorem remove {s result p : V} (h : Expansion L (Insert.insert p s) result)
    (shape : IsQuantifierFree L p) : Expansion L s (bitRemove p result) := by
  intro q member
  obtain ⟨different,mem⟩ := mem_bitRemove_iff.mp member
  obtain ⟨source,origin,inst⟩ := h q mem
  rcases mem_bitInsert_iff.mp origin with rfl | origin
  · exact (different (inst.eq_of_quantifierFree shape).symm).elim
  · exact ⟨source,origin,inst⟩

theorem existential {s result body term : V}
    (h : Expansion L (Insert.insert (substs1 L term body) s) result)
    (principal : ^∃ body ∈ s) (formed : IsSemiformula L 1 body)
    (typed : IsTerm L term) : Expansion L s result := by
  intro q member
  obtain ⟨source,origin,inst⟩ := h q member
  rcases mem_bitInsert_iff.mp origin with rfl | origin
  · exact ⟨^∃ body,principal,inst.prepend formed typed⟩
  · exact ⟨source,origin,inst⟩

theorem shift {s result : V} (h : Expansion L s result) :
    Expansion L (setShift L s) (setShift L result) := by
  intro q member
  obtain ⟨original,mem,rfl⟩ := mem_setShift_iff.mp member
  obtain ⟨source,origin,inst⟩ := h original mem
  exact ⟨Bootstrapping.shift L source,shift_mem_setShift origin,inst.shift⟩

end Expansion
end OpenTuring.FirstOrder.InternalHerbrand
