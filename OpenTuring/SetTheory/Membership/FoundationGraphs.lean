module
public import OpenTuring.SetTheory.Membership.Relations
public import Foundation.FirstOrder.SetTheory.FunctionSet

/-! Bridges from the membership-only pair and graph predicates to the
represented operations of a first-order set model. These interfaces do not
depend on machine configurations or on a particular set theory's syntax. -/
@[expose] public section
namespace OpenTuring.SetTheory.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]
local notation "E" => (fun x y : V => x ∈ y)

lemma pair_iff (a b p : V) : Pair E a b p ↔ p = {a,b} := by
  constructor
  · intro h; ext x; simpa using h x
  · rintro rfl; intro x; simp

lemma orderedPair_iff (a b p : V) : OrderedPair E a b p ↔ p = ⟨a,b⟩ₖ := by
  simp only [OrderedPair,pair_iff]
  constructor
  · rintro ⟨aa,ab,rfl,rfl,h⟩; simpa [kpair] using h
  · intro h; exact ⟨{a,a},{a,b},rfl,rfl,by simpa [kpair] using h⟩

lemma at_iff (f x y : V) : At E f x y ↔ ⟨x,y⟩ₖ ∈ f := by
  simp only [At,orderedPair_iff]
  constructor
  · rintro ⟨p,h,rfl⟩; exact h
  · intro h; exact ⟨_,h,rfl⟩

lemma functionOn_iff (f d : V) : FunctionOn E f d ↔ IsFunction f ∧ domain f = d := by
  simp only [FunctionOn,at_iff,orderedPair_iff]
  constructor
  · rintro ⟨ht,hp⟩
    have hf : f ∈ range f ^ d := by
      apply mem_function.intro
      · intro p h
        obtain ⟨x,y,hx,rfl⟩ := hp p h
        exact (mem_prod_iff).mpr ⟨x,hx,y,mem_range_of_kpair_mem h,rfl⟩
      · intro x hx; exact ht x hx
    exact ⟨IsFunction.of_mem hf,domain_eq_of_mem_function hf⟩
  · rintro ⟨hf,hd⟩
    let _ := hf
    constructor
    · intro x hx
      exact exists_unique_of_mem_function (IsFunction.mem_function f) x (hd.symm ▸ hx)
    · intro p hp
      obtain ⟨x,y,rfl⟩ := IsFunction.mem_eq_kpair hp
      exact ⟨x,y,hd ▸ mem_domain_of_kpair_mem hp,rfl⟩

end OpenTuring.SetTheory.Arithmetic
