module
public import Foundation.FirstOrder.SetTheory.ZF.ZF
public import OpenTuring.SetTheory.Classes.MembershipClosed
public import OpenTuring.FirstOrder.MembershipFragment

public section
namespace OpenTuring.SetTheory.Classes

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

/-- A definable transitive class of the ambient ZF model. Definability
allows induction on the ordinals and natural numbers of that model. -/
class TransitiveClass {V : Type} [SetStructure V] (P : V → Prop) : Prop where
  mem {a b : V} : P a → b ∈ a → P b
  defined : ℒₛₑₜ-predicate[V] P

instance {V : Type} [SetStructure V] {P : V → Prop} [TransitiveClass P] : MembershipClosed P :=
  ⟨TransitiveClass.mem⟩

namespace TransitiveClass

variable {V : Type} [SetStructure V]
variable {P : V → Prop} [TransitiveClass P]

open OpenTuring.FirstOrder.MembershipFragment (Formula)

private noncomputable def guard {n : Nat} (i : Fin n) : SetTheorySemiformula V n :=
  (Rew.subst (fun _ : Fin 1 => Semiterm.bvar i)) ▹
    (TransitiveClass.defined (P := P)).definable.choose

private theorem guard_eval {n : Nat} (i : Fin n) (v : Fin n → V) :
    (guard (P := P) i).Eval v id ↔ P (v i) := by
  unfold guard
  rw [Semiformula.eval_substs]
  exact (TransitiveClass.defined (P := P)).definable.choose_spec.iff _

/-- Interpret a fixed formula in the class by guarding its quantifiers
with the ambient definition of class membership. -/
noncomputable def relativize (P : V → Prop) [TransitiveClass P] :
    {n : Nat} → Formula n → SetTheorySemiformula V n
  | _, .mem i j => .rel Language.Set.Rel.mem ![.bvar i, .bvar j]
  | _, .eq i j => .rel Language.Set.Rel.eq ![.bvar i, .bvar j]
  | _, .bot => ⊥
  | _, .imp p q => relativize P p 🡒 relativize P q
  | _, .ex p => .exs (guard (P := P) 0 ⋏ relativize P p)

theorem relativize_eval {n : Nat} (φ : Formula n) (v : Fin n → Subtype P) :
    (relativize P φ).Eval (fun i => (v i).val) id ↔ φ.eval (· ∈ ·) v := by
  induction φ with
  | mem i j => rfl
  | eq i j => exact Subtype.ext_iff.symm
  | bot => rfl
  | imp p q hp hq =>
    simp only [relativize, Formula.eval, LogicalConnective.HomClass.map_imply, LogicalConnective.Prop.arrow_eq, hp v, hq v]
  | ex body ih =>
    have prepend (x : Subtype P) :
        (fun i => (Fin.cases (motive := fun _ => Subtype P) x v i).val) =
          x.val :> (fun i => (v i).val) := by
      funext i
      cases i using Fin.cases <;> rfl
    change (∃ x : V, (guard (P := P) 0).Eval (x :> fun i => (v i).val) id ∧
      (relativize P body).Eval (x :> fun i => (v i).val) id) ↔
      ∃ x : Subtype P, body.eval (· ∈ ·) (Fin.cases x v)
    constructor
    · rintro ⟨x, inClass, found⟩
      let point : Subtype P := ⟨x, (guard_eval 0 _).mp inClass⟩
      exact ⟨point, (ih (Fin.cases point v)).mp (prepend point |>.symm ▸ found)⟩
    · rintro ⟨x, eval⟩
      exact ⟨x.val, (guard_eval 0 _).mpr x.property, prepend x ▸ (ih (Fin.cases x v)).mpr eval⟩

variable [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

class ContainsOmega (P : V → Prop) : Prop where
  omega_mem : P (ω : V)

section Basic

variable [Nonempty (Subtype P)]

omit [Nonempty (Subtype P)] in
theorem val_eq_empty (a : Subtype P) (empty : ∀ z : Subtype P, z ∉ a) : a.val = (∅ : V) := by
  apply mem_ext_iff.mpr
  intro z
  exact ⟨fun member => (empty ⟨z, TransitiveClass.mem a.property member⟩ member).elim,
    fun member => (not_mem_empty member).elim⟩

omit [Nonempty (Subtype P)] in
theorem val_eq_succ (a b : Subtype P)
    (successor : ∀ z : Subtype P, z ∈ b ↔ z = a ∨ z ∈ a) :
    b.val = SetTheory.succ a.val := by
  apply mem_ext_iff.mpr
  intro z
  rw [mem_succ_iff]
  constructor
  · intro inside
    let point : Subtype P := ⟨z, TransitiveClass.mem b.property inside⟩
    rcases (successor point).mp inside with same | earlier
    · exact .inl (congrArg Subtype.val same)
    · exact .inr earlier
  · rintro (rfl | earlier)
    · exact (successor a).mpr (.inl rfl)
    · exact (successor ⟨z, TransitiveClass.mem a.property earlier⟩).mpr (.inr earlier)

theorem empty_val [(Subtype P)↓[ℒₛₑₜ] ⊧* 𝗕𝗦𝗧] : (∅ : Subtype P).val = (∅ : V) :=
  val_eq_empty _ (by simp)

theorem succ_val [(Subtype P)↓[ℒₛₑₜ] ⊧* 𝗭] (a : Subtype P) :
    (SetTheory.succ a).val = SetTheory.succ a.val :=
  val_eq_succ a _ (fun _ => mem_succ_iff)

theorem ofNat_val [(Subtype P)↓[ℒₛₑₜ] ⊧* 𝗭] (n : Nat) :
    (SetTheory.ofNat n : Subtype P).val = (SetTheory.ofNat n : V) := by
  induction n with
  | zero => exact empty_val
  | succ n ih =>
    change (SetTheory.succ (SetTheory.ofNat n : Subtype P)).val = SetTheory.succ (SetTheory.ofNat n : V)
    rw [succ_val, ih]

/-- The internal ω is absolute, including for nonstandard models. -/
theorem omega_val [(Subtype P)↓[ℒₛₑₜ] ⊧* 𝗭𝗙] (hasOmega : P (ω : V)) :
    (ω : Subtype P).val = (ω : V) := by
  let w : Subtype P := ⟨ω, hasOmega⟩
  have inductiveClass : IsInductive w := by
    constructor
    · change (∅ : Subtype P).val ∈ (ω : V)
      rw [empty_val]
      exact empty_mem_ω
    · intro a member
      change (SetTheory.succ a).val ∈ (ω : V)
      rw [succ_val]
      exact ω_succ_closed member
  have inductiveAmbient : IsInductive (ω : Subtype P).val := by
    constructor
    · rw [← (empty_val (P := P))]
      exact (ω_isInductive (V := Subtype P)).1
    · intro a member
      let point : Subtype P := ⟨a, TransitiveClass.mem (ω : Subtype P).property member⟩
      have next : (SetTheory.succ point).val ∈ (ω : Subtype P).val :=
        (ω_isInductive (V := Subtype P)).2 point member
      rw [succ_val] at next
      exact next
  exact subset_antisymm
    (fun i hi => inductiveClass.ω_subset ⟨i, TransitiveClass.mem (ω : Subtype P).property hi⟩ hi)
    inductiveAmbient.ω_subset

variable [(Subtype P)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
/-- Internal power sets contain exactly the ambient subsets that belong
to the class. -/
theorem power_mem_iff (a : Subtype P) (x : V) :
    x ∈ (℘ a).val ↔ x ⊆ a.val ∧ P x := by
  constructor
  · intro hx
    let y : Subtype P := ⟨x, TransitiveClass.mem (℘ a).property hx⟩
    exact ⟨(subset_iff y a).mp (mem_power_iff.mp (show y ∈ ℘ a from hx)), y.property⟩
  · rintro ⟨subset, known⟩
    let y : Subtype P := ⟨x, known⟩
    exact mem_power_iff.mpr ((subset_iff y a).mpr subset)

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
theorem power_transitive (a : Subtype P) (transitive : IsTransitive a.val) :
    IsTransitive (℘ a).val := by
  constructor
  intro y hy z hz
  obtain ⟨sub, known⟩ := (power_mem_iff a y).mp hy
  exact (power_mem_iff a z).mpr
    ⟨transitive.transitive z (sub z hz), TransitiveClass.mem known hz⟩

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] [Nonempty (Subtype P)] [(Subtype P)↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
theorem ordinal_iff (a : Subtype P) : IsOrdinal a ↔ IsOrdinal a.val := by
  rw [isOrdinal_iff, isOrdinal_iff, transitive_iff]
  refine and_congr Iff.rfl ⟨?_, ?_⟩
  · intro compare x hx y hy
    let p : Subtype P := ⟨x, TransitiveClass.mem a.property hx⟩
    let q : Subtype P := ⟨y, TransitiveClass.mem a.property hy⟩
    exact (compare p hx q hy).imp id (Or.imp (congrArg Subtype.val) id)
  · intro compare x hx y hy
    exact (compare x.val hx y.val hy).imp id (Or.imp Subtype.ext id)

theorem singleton_val (a : Subtype P) : ({a} : Subtype P).val = {a.val} := by
  apply mem_ext_iff.mpr
  intro z
  rw [mem_singleton_iff]
  constructor
  · intro h
    let z' : Subtype P := ⟨z, TransitiveClass.mem ({a} : Subtype P).property h⟩
    exact congrArg Subtype.val (mem_singleton_iff.mp (show z' ∈ ({a} : Subtype P) from h))
  · rintro rfl
    exact (mem_singleton_iff.mpr rfl : a ∈ ({a} : Subtype P))

theorem sUnion_val (a : Subtype P) : (⋃ˢ a).val = ⋃ˢ a.val := by
  apply mem_ext_iff.mpr
  intro z
  rw [mem_sUnion_iff]
  constructor
  · intro h
    let p : Subtype P := ⟨z, TransitiveClass.mem (⋃ˢ a).property h⟩
    obtain ⟨x, hx, hit⟩ := mem_sUnion_iff.mp (show p ∈ ⋃ˢ a from h)
    exact ⟨x.val, hx, hit⟩
  · rintro ⟨y, hy, hz⟩
    let q : Subtype P := ⟨y, TransitiveClass.mem a.property hy⟩
    let p : Subtype P := ⟨z, TransitiveClass.mem q.property hz⟩
    exact (mem_sUnion_iff.mpr ⟨q, hy, hz⟩ : p ∈ ⋃ˢ a)

theorem inter_val (a b : Subtype P) : (a ∩ b).val = a.val ∩ b.val := by
  apply mem_ext_iff.mpr
  intro x
  constructor
  · intro hx
    let p : Subtype P := ⟨x, TransitiveClass.mem (a ∩ b).property hx⟩
    have inside : p ∈ a ∩ b := hx
    obtain ⟨left, right⟩ := mem_inter_iff.mp inside
    exact mem_inter_iff.mpr ⟨left, right⟩
  · intro hx
    obtain ⟨left, right⟩ := mem_inter_iff.mp hx
    let p : Subtype P := ⟨x, TransitiveClass.mem a.property left⟩
    show p ∈ a ∩ b
    exact mem_inter_iff.mpr ⟨left, right⟩

theorem sdiff_val (a b : Subtype P) : (a \ b).val = a.val \ b.val := by
  apply mem_ext_iff.mpr
  intro x
  constructor
  · intro hx
    let p : Subtype P := ⟨x, TransitiveClass.mem (a \ b).property hx⟩
    have inside : p ∈ a \ b := hx
    obtain ⟨left, right⟩ := mem_sdiff_iff.mp inside
    exact mem_sdiff_iff.mpr ⟨left, fun h => right (show p ∈ b from h)⟩
  · intro hx
    obtain ⟨left, right⟩ := mem_sdiff_iff.mp hx
    let p : Subtype P := ⟨x, TransitiveClass.mem a.property left⟩
    show p ∈ a \ b
    exact mem_sdiff_iff.mpr ⟨left, fun h => right (show x ∈ b.val from h)⟩

theorem insert_val (a b : Subtype P) : (insert a b : Subtype P).val = insert a.val b.val := by
  apply mem_ext_iff.mpr
  intro x
  rw [mem_insert]
  constructor
  · intro h
    let p : Subtype P := ⟨x, TransitiveClass.mem (insert a b).property h⟩
    exact (mem_insert.mp (show p ∈ insert a b from h)).imp (congrArg Subtype.val) id
  · rintro (rfl | h)
    · exact (mem_insert.mpr (Or.inl rfl) : a ∈ insert a b)
    · exact (mem_insert.mpr (Or.inr h) : (⟨x, TransitiveClass.mem b.property h⟩ : Subtype P) ∈ insert a b)

end Basic
end TransitiveClass
end OpenTuring.SetTheory.Classes
