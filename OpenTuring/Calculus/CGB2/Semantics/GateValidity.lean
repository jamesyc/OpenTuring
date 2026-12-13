module
public import OpenTuring.Calculus.CGB2.Semantics.Definability
public import OpenTuring.Calculus.CGB2.Semantics.Logic
public import OpenTuring.SetTheory.GateModel.Hull
@[expose] public section

namespace OpenTuring.Calculus.CGB2.Semantics
open Primitive OpenTuring.Calculus.CGB2 OpenTuring.GateModel
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V]
local notation "E" => (fun x y : V => x ∈ y)

omit [SetStructure V] in
private theorem update_shadow (s : Nat → V) (i j : Nat) (x y z : V) :
    OpenTuring.Store.set (OpenTuring.Store.set (OpenTuring.Store.set s i x) j y) i z = OpenTuring.Store.set (OpenTuring.Store.set s j y) i z := by
  funext k
  by_cases h : k = i <;> simp [OpenTuring.Store.set, h]

omit [SetStructure V] in
private theorem update_at (s : Nat → V) (i j : Nat) (x : V) :
    OpenTuring.Store.set s i x j = (if j = i then x else s j) := rfl

private theorem holds_under_update (a i : Nat) (different : a ≠ i)
    (s : Nat → V) (x y : V) :
    Holds E (OpenTuring.Store.set (OpenTuring.Store.set s a x) i y) a ↔ Holds E (OpenTuring.Store.set s i y) a := by
  rw [update_comm s different]
  exact holds_update_self E a _ x

private theorem holds_erase_self (a i j : Nat) (hai : a ≠ i) (haj : a ≠ j)
    (s : Nat → V) (c x y : V) :
    Holds E (OpenTuring.Store.set (OpenTuring.Store.set (OpenTuring.Store.set s a c) i x) j y) a ↔
      Holds E (OpenTuring.Store.set (OpenTuring.Store.set s i x) j y) a := by
  rw [update_comm s hai, update_comm (OpenTuring.Store.set s i x) haj]
  exact holds_update_self E a _ c

private theorem vm_valid (a d h : Nat) (had : a ≠ d) (hah : a ≠ h) (s : Nat → V) :
    Holds E s (cVMQ a d h) := by
  simp only [cVMQ, holds_implication, holds_membership, holds_quantifier, OpenTuring.Store.set,
    Ne.symm had, Ne.symm hah, ite_false]
  exact fun h _ => h

private theorem a34_valid (a d h : Nat) (had : a ≠ d) (hah : a ≠ h) (s : Nat → V) :
    Holds E s (cA34Q a d h) := by
  simp only [cA34Q, holds_implication, holds_quantifier, holds_membership,
    holds_inequality, holds_falsum, OpenTuring.Store.set, Ne.symm had, Ne.symm hah, ite_false, ite_true]
  intro failure same
  apply failure <;> intro x <;> simp only [same, imp_self]

private theorem covered_rule {P : V → Prop} {C : V}
    (covered : (∃ y, P y) → ∃ y ∈ C, P y) :
    ∀ y, P y → (∀ z, P z → z ∉ C) → False := by
  intro y hy omitted
  obtain ⟨z, hz, hp⟩ := covered ⟨y, hy⟩
  exact omitted z hp hz

/-- A definable hull proves every native gate instance. The coincident-label
case is included; no unmentioned `d ≠ h` condition is imposed. -/
theorem gateValid_of_gateHull [GateHull V] : GateValid E := by
  classical
  intro a d h had hah s
  have : Nonempty V := ⟨s d⟩
  simp only [cAxG, holds_implication, holds_falsum]
  intro excluded
  have core := excluded (vm_valid a d h had hah s) (a34_valid a d h had hah s)
  simp only [cCoreQ, cHB, cHP, cHS, cSubQ, holds_implication,
    holds_quantifier, holds_membership, holds_falsum] at core
  by_cases distinct : d = h
  · subst h
    let R : V → V → Prop := fun _ v => Holds E (OpenTuring.Store.set s d v) a
    have hR : ℒₛₑₜ-relation R := by
      simpa only [R, update_twice] using holds_relation_definable a d d s
    obtain ⟨C, covered, closed⟩ := GateHull.witnessHull R hR (s d)
    simp only [update_twice, update_at, had, Ne.symm had, ite_false, ite_true,
      holds_under_update a d had, imp_self, forall_const] at core
    have hb := covered_rule covered
    apply core C hb
    intro z failed hz
    obtain ⟨x, hx⟩ := (closed z hz).1
    exact failed z hx hb
  · let R : V → V → Prop := fun u v => Holds E (OpenTuring.Store.set (OpenTuring.Store.set s d u) h v) a
    have hR : ℒₛₑₜ-relation R := holds_relation_definable a d h s
    obtain ⟨C, covered, closed⟩ := GateHull.witnessHull R hR (s d)
    simp only [update_twice, update_shadow, update_at, had, hah, Ne.symm had, Ne.symm hah,
      distinct, Ne.symm distinct, ite_false, ite_true,
      holds_erase_self a d h had hah, holds_erase_self a h d hah had,
      holds_under_update a h hah, update_comm s (Ne.symm distinct)] at core
    apply core C
    · simpa only [R, update_current] using covered_rule covered
    · intro z failed hz
      obtain ⟨⟨x, hx⟩, cover⟩ := closed z hz
      apply failed x hx
      intro u hu
      exact covered_rule (cover u (fun y hy => Classical.byContradiction (fun hn => hu y hn hy)))


end OpenTuring.Calculus.CGB2.Semantics
