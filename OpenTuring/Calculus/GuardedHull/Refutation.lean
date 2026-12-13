module
public import OpenTuring.Calculus.GuardedHull.Scope
public import OpenTuring.Calculus.CGB2.Proof.Elimination

@[expose] public section
namespace OpenTuring.Calculus.GuardedHull.World
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] {P : V → Prop} {R : Rules P}
noncomputable section
variable {w v : World R} {i j k x y z a b c d : V}

open OpenTuring.ClassicalProof.Arithmetic OpenTuring.ClassicalProof.Arithmetic.PAM
open OpenTuring.ClassicalProof.Arithmetic.Internal OpenTuring.Arithmetic.Model
open OpenTuring.Arithmetic.NativePA OpenTuring.Arithmetic.NativePA.Pairing
attribute [local instance] OpenTuring.Arithmetic.NativePA.arithmeticStructure
local instance : PAModel V := model
open scoped Classical
open OpenTuring.Calculus.GuardedHull.World.Matrix

namespace Embedding

open OpenTuring.FirstOrder OpenTuring.Calculus.CGB2.Proof

def signs (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] : V :=
  marker (tag 0) (tag 1) (tag 2)

def Marked (R : Rules P) (p : PAM V) : Prop :=
  ∀ w : World R, w.holds (signs V) → w.holds (translate p)

theorem sign_iff : w.holds (signs V) ↔
    w.Inc (tag 0) (tag 1) ∧ ¬ w.Inc (tag 0) (tag 2) :=
  marker_iff (tag_injective.ne (by simp)) (tag_injective.ne (by simp))

theorem site_ne {s t : PAM V} (h : s ≠ t) : site s.raw ≠ site t.raw :=
  site_injective.ne (fun e => h (PAM.ext e))

private theorem gate (defP : ℒₒᵣ-predicate P) (a d h : PAM V)
    (ad : a ≠ d) (ah : a ≠ h) : Marked R (cAxGA _ a d h) := by
  intro w mark
  obtain ⟨m,no⟩ := sign_iff.mp mark
  have ba := binder R a.raw
  have bd := binder R d.raw
  have bh := binder R h.raw
  have ad' := site_ne ad
  have ah' := site_ne ah
  have bn := reserved R (show (1 : V) < 2 by simp)
  have bt := reserved R (lt_trans (show (1 : V) < 2 by simp) Exponential.two_lt_three)
  have vac : w.holds (translate (cVMQA _ a d h)) := by
    simp only [cVMQA,imp,all,mem,World.imp,box,nonmember_iff]
    intro n v r mv
    exact n ((r.fixed (ba.good w) (ba.good v) ah' ad').mp mv)
  have congr : w.holds (translate (cA34QA _ a d h)) := by
    simp only [cA34QA,imp,all,mem,ne,falsum]
    apply w.imp.mpr
    intro bad
    by_contra eq
    have tests := congruence_tests m bt.good (apart _ Exponential.three_lt_four).symm
      (apart _ Exponential.three_lt_four).symm bt.left bt.right ba.good ad' ah' ba.left ba.right eq
    exact w.bot (w.imp.mp (w.imp.mp bad tests.1) tests.2)
  have core : ¬ w.holds (translate (cCoreQA _ a d h)) := by
    simp only [cCoreQA,cHBA,cHPA,cHSA,cSubQA,imp,all,mem,falsum,nonmember,
      ite_eq_right ah',ite_eq_right ad'.symm,ite_eq_right ah'.symm]
    exact hull_witness defP m no bn ba bh bd (apart _ Exponential.two_lt_four)
      ah' ad' (scoped_at R defP a)
  simp only [cAxGA,imp,falsum]
  exact w.imp.mpr fun bad => (core (w.imp.mp (w.imp.mp bad vac) congr)).elim

theorem rules (R : Rules P) (defP : ℒₒᵣ-predicate P) : CProofRules (Marked R) where
  zero w _ := by rw [zero]; exact w.thm R.zero
  a16 a d h w _ := by
    simp only [cAxA16A,imp,all,falsum]
    exact w.thm ((R.quant (site h.raw)).a16 (translate a) (translate d))
  a5 a d h w mark := by
    simp only [cAxA5'A,imp,all]
    obtain ⟨φ,e,adm,_⟩ := scoped_at R defP h
    rw [← e]
    exact w.imp.mpr (Matrix.exchange defP (sign_iff.mp mark).1 (binder R _) (binder R _) adm)
  a2 d h w mark := by
    simp only [cAxA2A,imp,all,ne,falsum]
    have bd := binder R d.raw
    have bh := binder R h.raw
    have bt := reserved R (lt_trans (show (1 : V) < 2 by simp) Exponential.two_lt_three)
    exact w.imp.mpr fun bad => (equality_witness (sign_iff.mp mark).1
      bd.good bd.left bd.right bh.good bh.left bh.right bt.good
      (apart _ Exponential.three_lt_four).symm (apart _ Exponential.three_lt_four).symm
      bt.left bt.right bad).elim
  a7 a d h u _ w _ := by
    simp only [cAxA7A,imp,World.imp]
    tauto
  gate := gate defP
  mp first second w mark := by
    have e := first w mark
    rw [imp] at e
    exact w.imp.mp e (second w mark)
  gen x {p} prev w mark := by
    rw [all]
    have bx := binder R x.raw
    refine box.mpr fun v s => prev v ?_
    exact s.marker_forward bx.good (tag_injective.ne (by simp)) (tag_injective.ne (by simp))
      bx.left bx.right (apart _ Exponential.two_lt_four) mark

theorem marked_iff (R : Rules P) (p : PAM V) :
    Marked R p ↔ P (cI (signs V) (translate p)) := by
  rw [← valid_iff R]
  simp only [Marked,World.imp]

/-- The proof certificate may have nonstandard length. Induct on its
internal line numbers using the arithmetic form of marked validity. -/
theorem of_proof (R : Rules P) (defP : ℒₒᵣ-predicate P) {p : PAM V}
    (proof : CProofA (PAM V) p) : Marked R p := by
  refine (rules R defP).eliminate pam_models_PA ?_ proof
  intro len a b valid step i
  let := defP
  let := image_defined (V := V)
  let line (j : V) := (betaA (PAM V) a b (wrap j)).raw
  let : ℒₒᵣ-function₁ line :=
    function_raw (pa_definable_beta pam_models_PA (.const a) (.const b) (.proj 0))
  have invariant : ℒₒᵣ-predicate (fun j : V =>
      leA (PAM V) (wrap j) len → Marked R (betaA (PAM V) a b (wrap j))) := by
    refine Language.Definable.imp
      (definable_raw (FiniteDefinable.app₂ definable_le (FiniteDefinableFunction.proj 0) (.const len))) ?_
    simp only [marked_iff R]
    change Language.Definable ℒₒᵣ (fun xs : Fin 1 → V => P (cI (signs V) (image (line (xs 0)))))
    definability
  refine OpenTuring.ArithmeticModel.order_induction invariant ?_ i.raw
  intro j ih
  exact step (wrap j) fun k lt => ih k.raw (wrap_lt.mp ((ltA_pam_iff _ _).mp lt))

/-- A CGB2 refutation forces code one in any definable split target.
Code one and propositional bottom are never identified in the target. -/
theorem refutation (R : Rules P) (defP : ℒₒᵣ-predicate P)
    (proof : CInconsistentA (PAM V)) : P 1 := by
  apply (valid_iff R).mp
  intro w
  obtain ⟨v,m⟩ := joint (a := tag 0) w (tag_good R 1) (tag_good R 2)
    (tag_injective.ne (by simp)) (tag_injective.ne (by simp)) (tag_injective.ne (by simp))
  have h := of_proof R defP proof v m
  rw [one] at h
  exact (v.bot h).elim

end Embedding

end
end OpenTuring.Calculus.GuardedHull.World
