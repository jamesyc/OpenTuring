module
public import OpenTuring.SetTheory.ConfigurationCoding
public import OpenTuring.SetTheory.Membership.FoundationGraphs
@[expose] public section
namespace OpenTuring.SetTheory.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]
local notation "E" => (fun x y : V => x ∈ y)
lemma empty_iff (a : V) : Empty E a ↔ a = ∅ := by
 constructor
 · intro h; ext x; simpa using h x
 · rintro rfl; simp [Empty]
lemma succ_iff (a b : V) : Succ E a b ↔ b = SetTheory.succ a := by
 constructor
 · intro h; ext x; simpa only [mem_succ_iff, or_comm] using h x
 · rintro rfl; intro x; simp only [mem_succ_iff, or_comm]
lemma inductive_iff (a : V) : Inductive E a ↔ IsInductive a := by
 simp only [Inductive,empty_iff,succ_iff]
 constructor
 · rintro ⟨⟨z,rfl,hz⟩,hs⟩
   exact ⟨hz,fun x hx => by obtain ⟨y,rfl,hy⟩ := hs x hx; exact hy⟩
 · intro h
   exact ⟨⟨∅,rfl,h.1⟩,fun x hx => ⟨_,rfl,h.2 x hx⟩⟩
lemma omega_iff (w : V) : Omega E w ↔ w = ω := by
 simp only [Omega,inductive_iff]
 constructor
 · rintro ⟨hi,hm⟩
   ext x
   exact ⟨fun hx => hm ω ω_isInductive x hx,fun hx => hi.ω_subset x hx⟩
 · rintro rfl
   exact ⟨ω_isInductive,fun a ha x hx => ha.ω_subset x hx⟩
lemma natObject_iff (x : V) : NatObject E x ↔ x ∈ (ω : V) := by
 simp only [NatObject,omega_iff]
 constructor
 · rintro ⟨w,rfl,h⟩; exact h
 · intro h; exact ⟨ω,rfl,h⟩
lemma numeral_iff (n : Nat) (x : V) : Numeral E n x ↔ x = (n : V) := by
 induction n generalizing x with
 | zero => simpa only [Numeral,cast_zero_def,zero_def] using empty_iff x
 | succ n ih =>
   simp only [Numeral,ih,succ_iff,num_succ_def]
   constructor
   · rintro ⟨y,rfl,h⟩; exact h
   · intro h; exact ⟨_,rfl,h⟩
end OpenTuring.SetTheory.Arithmetic
