module

public import OpenTuring.ClassicalProof.Named.Syntax
public import Mathlib.Logic.Function.Basic

/-! Interpret the named-variable derivation calculus in membership structures. -/

@[expose] public section
namespace OpenTuring.ClassicalProof.Named

variable {V : Type u} (E : V → V → Prop)

def Holds (s : Nat → V) : FOFormula → Prop
  | .bot => False
  | .eq x y => s x = s y
  | .mem x y => E (s x) (s y)
  | .imp p q => Holds s p → Holds s q
  | .all x p => ∀ v, Holds (Function.update s x v) p

theorem holds_unused {i} (s : Nat → V) (v : V) {p : FOFormula} (hi : p.usesVar i = false) :
    Holds E (Function.update s i v) p ↔ Holds E s p := by
  induction p generalizing s with
  | bot => rfl
  | eq a b | mem a b =>
    simp only [FOFormula.usesVar, Bool.or_eq_false_iff, natEq_eq_false] at hi
    simp only [Holds, Function.update_of_ne hi.1.symm, Function.update_of_ne hi.2.symm]
  | imp p q ip iq =>
    simp only [FOFormula.usesVar, Bool.or_eq_false_iff] at hi
    exact imp_congr (ip _ hi.1) (iq _ hi.2)
  | all x p ih =>
    simp only [FOFormula.usesVar, Bool.or_eq_false_iff, natEq_eq_false] at hi
    unfold Holds
    apply forall_congr'; intro a
    rw [Function.update_comm hi.1]
    exact ih _ hi.2

theorem holds_subst (s : Nat → V) {x y : Nat} {p : FOFormula}
    (hx : p.hasBound x = false) (hy : p.hasBound y = false) :
    Holds E s (p.subst x y) ↔ Holds E (Function.update s x (s y)) p := by
  induction p generalizing s with
  | bot => rfl
  | eq a b | mem a b =>
    by_cases ha : a = x <;> by_cases hb : b = x <;>
      simp [Holds, FOFormula.subst, ha, hb]
  | imp p q ip iq =>
    simp only [FOFormula.hasBound, Bool.or_eq_false_iff] at hx hy
    exact imp_congr (ip _ hx.1 hy.1) (iq _ hx.2 hy.2)
  | all z p ih =>
    simp only [FOFormula.hasBound, Bool.or_eq_false_iff, natEq_eq_false] at hx hy
    simp only [FOFormula.subst, ite_eq_right hx.1.symm, Holds]
    apply forall_congr'; intro v
    rw [ih _ hx.2 hy.2, Function.update_of_ne hy.1, Function.update_comm hx.1.symm]

theorem nd_sound {Ax : FOFormula → Prop} (hAx : ∀ p, Ax p → ∀ s : Nat → V, Holds E s p)
    {Γ p} (d : ND Ax Γ p) (s : Nat → V) (hs : ∀ q ∈ Γ, Holds E s q) : Holds E s p := by
  induction d generalizing s with
  | ax h => exact hAx _ h s
  | hyp h => exact hs _ h
  | weaken h _ ih => exact ih _ (fun q hq => hs q (h _ hq))
  | impI _ ih =>
    intro hp
    exact ih s (fun q hq => (List.mem_cons.mp hq).elim (fun e => e ▸ hp) (hs q))
  | impE _ _ ih1 ih2 => exact ih1 _ hs (ih2 _ hs)
  | efq => exact False.elim
  | dne => exact Classical.byContradiction
  | allI fresh _ ih =>
    intro a
    exact ih _ (fun q hq => (holds_unused E _ _ (fresh _ hq)).mpr (hs _ hq))
  | allE hx hy _ ih => exact (holds_subst E _ hx hy).mpr (ih _ hs _)
  | allDist => exact fun h h' a => h a (h' a)
  | eqRefl => rfl
  | eqTrans => exact fun h h' => h.symm.trans h'
  | eqMemL x y z =>
    change (s x = s y) → E (s x) (s z) → E (s y) (s z)
    exact fun e h => e ▸ h
  | eqMemR x y z =>
    change (s x = s y) → E (s z) (s x) → E (s z) (s y)
    exact fun e h => e ▸ h

@[simp] theorem holds_and (s : Nat → V) (p q : FOFormula) :
    Holds E s (p.and q) ↔ (Holds E s p ∧ Holds E s q) := by
  classical
  change ¬ (Holds E s p → ¬ Holds E s q) ↔ _
  simp
@[simp] theorem holds_ex (s : Nat → V) (i : Nat) (p : FOFormula) :
    Holds E s (.ex i p) ↔ ∃ v, Holds E (Function.update s i v) p := by
  classical
  change (¬ ∀ v, ¬ Holds E (Function.update s i v) p) ↔ _
  simp

end OpenTuring.ClassicalProof.Named
