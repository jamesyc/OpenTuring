module
public import OpenTuring.Calculus.CGB2.Primitive
public import OpenTuring.Calculus.CGB2.Quantifiers
open OpenTuring.Encoding.Pairing

@[expose] public section

namespace OpenTuring.Calculus.CGB2
open OpenTuring.Calculus.SevenHead.Generic
open Primitive

namespace Primitive.Formula

/-- A formula using membership, implication, falsity and quantifiers only. -/
def Pure : Formula → Prop
  | .F | .N _ _ => True
  | .I p q => p.Pure ∧ q.Pure
  | .Q _ p => p.Pure
  | .E _ _ => False

/-- Freshness includes bound labels; this stronger syntactic condition makes
the small reusable substitution lemmas independent of alpha-conversion. -/
def Fresh (x : Nat) : Formula → Prop
  | .F => True
  | .I p q => p.Fresh x ∧ q.Fresh x
  | .Q y p => x ≠ y ∧ p.Fresh x
  | .N y z | .E y z => x ≠ y ∧ x ≠ z

theorem fresh_of_code_le (p : Formula) {x : Nat} (hx : p.code ≤ x) : p.Fresh x := by
  induction p with
  | F => trivial
  | I p q hp hq =>
    have hl := Cantor.right_le q.code p.code
    have hr := Cantor.left_le q.code p.code
    simp only [code, cI] at hx
    exact ⟨hp (by omega), hq (by omega)⟩
  | Q y p hp =>
    have hl := Cantor.left_le y p.code
    have hr := Cantor.right_le y p.code
    simp only [code, cQ] at hx
    exact ⟨by omega, hp (by omega)⟩
  | N y z =>
    have hl := Cantor.left_le y z
    have hr := Cantor.right_le y z
    simp only [code, cM] at hx
    exact ⟨by omega, by omega⟩
  | E y z =>
    have hl := Cantor.left_le y z
    have hr := Cantor.right_le y z
    simp only [code, cE] at hx
    exact ⟨by omega, by omega⟩

end Primitive.Formula

private abbrev L := proofLogic

/-- The first conjunct of the native gate gives atomic vacuity. -/
theorem proof_membership_vacuity (x a b : Nat) (ha : x ≠ a) (hb : x ≠ b) :
    CGB2Proof (cI (cM a b) (cQ x (cM a b))) := by
  have gate : L.Ctx [L.neg (cVMQ x a b)]
      (L.neg (cI (cVMQ x a b) (cI (cA34Q x a b) (cCoreQ x a b)))) :=
    .thm (.axG x a b ha hb)
  have bad : L.Ctx [cVMQ x a b, L.neg (cVMQ x a b)] cF :=
    .mp .head (Logic.Ctx.head.up _)
  exact (Logic.Ctx.mp (bad.explosion _).deduction gate).byContra.empty

/-- The gate also supplies its hull conclusion independently of the two
atomic conjuncts. -/
theorem proof_hull (a d h : Nat) (had : a ≠ d) (hah : a ≠ h) :
    CGB2Proof (cI (cCoreQ a d h) cF) :=
  proof_comp (proof_comp (proof_k _ _) (proof_k _ _)) (.axG a d h had hah)

/-- A universal falsity refutes itself, using the native equality witness. -/
theorem proof_forall_bot (x : Nat) : CGB2Proof (cI (cQ x cF) cF) :=
  proof_comp (proof_forall_mono x (proof_explosion (cE x x))) (.axA2 x x)

/-- Vacuity for any pure membership formula, proved by its syntax rather
than by a collection of formula-specific certificates. -/
theorem proof_vacuity (x : Nat) (p : Formula) (pure : p.Pure) (fresh : p.Fresh x) :
    CGB2Proof (cI p.code (cQ x p.code)) := by
  induction p with
  | F => exact proof_explosion _
  | I p q hp hq => exact L.implicationVacuity x _ _ (hp pure.1 fresh.1) (hq pure.2 fresh.2)
  | Q y p hp => exact L.universalVacuity x y _ (hp pure fresh.2)
  | N y z => exact proof_membership_vacuity x z y fresh.2 fresh.1
  | E y z => exact pure.elim

private theorem selfInstance_aux (x ψ : Nat) (p : Formula) (pure : p.Pure)
    (different : p.code ≠ x) (forward : CGB2Proof (cI ψ (cI p.code cF)))
    (backward : CGB2Proof (cI (cI ψ cF) p.code)) : CGB2Proof (cI (cQ x ψ) ψ) := by
  let a := p.code
  let bin := cQ x (cI a (cM a x))
  let X := cI a (cI bin cF)
  let B := cQ x X
  let P := cHP a (a + 1) x
  have toBin : CGB2Proof (cI (cQ x (cI a cF)) bin) :=
    proof_forall_mono x (by
      have h : L.Ctx [a, L.neg a] cF := .mp .head (Logic.Ctx.head.up _)
      exact (h.explosion _).deduction.deduction.empty)
  have notX : L.Ctx [a, cQ x (cI a cF)] (L.neg X) := by
    have n : L.Ctx [X, a, cQ x (cI a cF)] (L.neg bin) :=
      .mp (.hyp (by simp)) .head
    have b : L.Ctx [X, a, cQ x (cI a cF)] bin := .mp (.hyp (by simp)) (.thm toBin)
    exact (Logic.Ctx.mp b n).deduction
  have q : L.Ctx [a, cQ x (cI a cF)] (cQ x (cI B (cI P cF))) :=
    (notX.forallNotAll_of_refuted x).forallMp x (.thm (.gen x (by
      have h : L.Ctx [B, L.neg B] cF := .mp .head (Logic.Ctx.head.up _)
      exact (h.explosion _).deduction.deduction.empty)))
  have vac : ∀ c ∈ [a, cQ x (cI a cF)], CGB2Proof (cI c (cQ a c)) := by
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact proof_vacuity a p pure (p.fresh_of_code_le (Nat.le_refl _))
    · exact proof_vacuity a (.Q x (.I p .F)) ⟨pure, trivial⟩
        ⟨different, p.fresh_of_code_le (Nat.le_refl _), trivial⟩
  have qcore : L.Ctx [a, cQ x (cI a cF)] (cQ x (cCoreQ a (a + 1) x)) :=
    .mp (q.generalize a vac) (.thm (.axA5' x a _))
  have bad : L.Ctx [a, cQ x (cI a cF)] cF :=
    .mp (qcore.forallMp x (.thm (.gen x (proof_hull a (a + 1) x (by omega) different))))
      (.thm (proof_forall_bot x))
  have inst : CGB2Proof (cI (cQ x (cI a cF)) (cI a cF)) := bad.deduction.deduction.empty
  have qnot : L.Ctx [L.neg ψ, cQ x ψ] (cQ x (cI a cF)) :=
    .mp (Logic.Ctx.head.up _) (.thm (proof_forall_mono x forward))
  have pa : L.Ctx [L.neg ψ, cQ x ψ] a := .mp .head (.thm backward)
  exact (Logic.Ctx.mp pa (.mp qnot (.thm inst))).byContra.deduction.empty

/-- Universal self-instantiation for every pure membership formula follows
from the literal native gate. No quantifier-elimination axiom is added. -/
theorem proof_selfInstance (x : Nat) (p : Formula) (pure : p.Pure) :
    CGB2Proof (cI (cQ x p.code) p.code) := by
  have dni (a : Nat) : CGB2Proof (cI a (cI (cI a cF) cF)) := by
    have h : L.Ctx [L.neg a, a] cF := .mp (Logic.Ctx.head.up _) .head
    exact h.deduction.deduction.empty
  by_cases h : (Formula.I p .F).code = x
  · apply selfInstance_aux x p.code (.I (.I (.I p .F) .F) .F)
      ⟨⟨⟨pure, trivial⟩, trivial⟩, trivial⟩
    · have a := Cantor.right_le cF p.code
      have b := Cantor.right_le cF (cI p.code cF)
      have c := Cantor.right_le cF (cI (cI p.code cF) cF)
      simp only [Formula.code, cI] at h ⊢
      unfold cI at a b c
      omega
    · exact proof_comp (dni _) (dni _)
    · exact dni _
  · exact selfInstance_aux x p.code (.I p .F) ⟨pure, trivial⟩ h (dni _) (proof_identity _)

end OpenTuring.Calculus.CGB2
