module
public import OpenTuring.Calculus.CGB2.Named.Tait.Core
@[expose] public section

namespace OpenTuring.Calculus.CGB2.Named.Tait
open OpenTuring.ClassicalProof.Named
open OpenTuring.Internal OpenTuring.Internal.Tait
open OpenTuring.Calculus.CGB2.Primitive
open OpenTuring.Calculus.CGB2.Named.Semantics
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

noncomputable def equality (a b : Nat) : FOFormula :=
  .and (.all (rlab 0) (.iff (.mem (rlab 0) a) (.mem (rlab 0) b)))
    (.all (rlab 0) (.iff (.mem a (rlab 0)) (.mem b (rlab 0))))

noncomputable def membership (a b : Nat) : FOFormula :=
  .ex (rlab 1) (.ex (rlab 2)
    (.and (.and (equality a (rlab 1)) (equality b (rlab 2))) (.mem (rlab 1) (rlab 2))))

@[simp] theorem source_equality (a b : Nat) : sourceCode (equality a b) = ceqv a b := rfl
@[simp] theorem source_membership (a b : Nat) : sourceCode (membership a b) = atomL 1 a b := by
  simp only [membership,source_ex,source_equality,sourceCode,atomL,
    one_ne_zero,ite_false,cand,cex,cneg,ofNat_nat]

theorem supported_equality {a b : Nat} (ha : a ≠ rlab 0) (hb : b ≠ rlab 0) :
    Supported (equality a b) := by
  simp only [equality,FOFormula.iff,FOFormula.and,FOFormula.not,Supported]
  tauto

theorem supported_membership {a b : Nat} (ha : NotRes a) (hb : NotRes b) :
    Supported (membership a b) := by
  have e₁ := supported_equality ha.1 (show rlab (1 : Nat) ≠ rlab 0 by simp)
  have e₂ := supported_equality hb.1 (show rlab (2 : Nat) ≠ rlab 0 by simp)
  have ne : rlab (1 : Nat) ≠ rlab 2 := by simp
  simp only [membership,FOFormula.ex,FOFormula.and,FOFormula.not,Supported]
  tauto

theorem equality_free {a b x : Nat} (free : (equality a b).hasFree x = true) : x = a ∨ x = b := by
  simp only [equality,FOFormula.hasFree,Bool.or_eq_true,Bool.and_eq_true,
    Bool.not_eq_true',natEq_eq_true,natEq_eq_false,Bool.false_eq_true,or_false] at free
  tauto

theorem membership_free {a b x : Nat} (free : (membership a b).hasFree x = true) : x = a ∨ x = b := by
  simp only [membership,FOFormula.hasFree,Bool.or_eq_true,Bool.and_eq_true,
    Bool.not_eq_true',natEq_eq_true,natEq_eq_false,Bool.false_eq_true,or_false] at free
  have e₁ := equality_free (a := a) (b := rlab 1) (x := x)
  have e₂ := equality_free (a := b) (b := rlab 2) (x := x)
  tauto

/-- Extensionality is the only model condition used by the standard literal
translation. The reverse membership clause in equality is automatic for actual equality. -/
def Extensional {V : Type*} (E : V → V → Prop) : Prop :=
  ∀ a b, (∀ z, E z a ↔ E z b) → a = b

variable {V : Type*} {E : V → V → Prop}

theorem equality_meaning (ext : Extensional E) {a b : Nat}
    (ha : a ≠ rlab 0) (hb : b ≠ rlab 0) (s : Nat → V) :
    eval E (equality a b) s ↔ s a = s b := by
  have shape : eval E (equality a b) s ↔
      (∀ z, E z (s a) ↔ E z (s b)) ∧ (∀ z, E (s a) z ↔ E (s b) z) := by
    rw [equality,eval_and]
    apply and_congr
    · apply forall_congr'
      intro z
      rw [eval_iff]
      simp only [eval,OpenTuring.Store.set,ha,hb,ite_false,ite_true]
    · apply forall_congr'
      intro z
      rw [eval_iff]
      simp only [eval,OpenTuring.Store.set,ha,hb,ite_false,ite_true]
  rw [shape]
  exact ⟨fun h => ext _ _ h.1,fun h => by simp [h]⟩

theorem membership_meaning (ext : Extensional E) {a b : Nat}
    (ha : NotRes a) (hb : NotRes b) (s : Nat → V) :
    eval E (membership a b) s ↔ E (s a) (s b) := by
  have r₁ : rlab (1 : Nat) ≠ rlab 0 := by simp
  have r₂ : rlab (2 : Nat) ≠ rlab 0 := by simp
  have r₁₂ : rlab (1 : Nat) ≠ rlab 2 := by simp
  simp only [membership,eval_ex,eval_and]
  simp_rw [equality_meaning ext ha.1 r₁,equality_meaning ext hb.1 r₂]
  have ha₂ : a ≠ rlab (2 : Nat) := by simpa only [ofNat_nat] using ha.2.2
  have hb₂ : b ≠ rlab (2 : Nat) := by simpa only [ofNat_nat] using hb.2.2
  simp only [eval,OpenTuring.Store.set,ha.2.1,ha₂,hb.2.1,hb₂,r₁₂,ite_false,ite_true]
  simp

end OpenTuring.Calculus.CGB2.Named.Tait
