module
public import OpenTuring.Calculus.CGB2.Codes
public import OpenTuring.Calculus.SevenHead.Generic.RestrictedImplication
public import OpenTuring.Calculus.SevenHead.Generic.Logic
open OpenTuring.Encoding.Pairing

@[expose] public section

namespace OpenTuring.Calculus.CGB2
open OpenTuring.Calculus.SevenHead

/-- Reuse the abstract restricted implicational basis with the actual native
codes. The ordering side condition is discharged by their constructor bounds. -/
def implicationRules : RestrictedImplication.Rules cI Nat.le (fun p => PLift (CGB2Proof p)) where
  mp h a := ⟨CGB2Proof.mp h.down a.down⟩
  row a b c u h := ⟨.axA7 c a b u h⟩
  refl := Nat.le_refl
  boundLeft := fun {u a} b h => by
    have := Cantor.right_le b a
    exact Nat.le_trans h (by simp only [cI]; omega)
  boundRight := fun {u b} a h => by
    have := Cantor.left_le b a
    exact Nat.le_trans h (by simp only [cI]; omega)

theorem proof_k (a b : Nat) : CGB2Proof (cI a (cI b a)) :=
  (RestrictedImplication.k implicationRules a b).down

theorem proof_s (a b c : Nat) : CGB2Proof (cI (cI a (cI b c)) (cI (cI a b) (cI a c))) :=
  (RestrictedImplication.s implicationRules a b c).down

theorem proof_identity (a : Nat) : CGB2Proof (cI a a) :=
  .mp (.mp (proof_s a (cI a a) a) (proof_k a (cI a a))) (proof_k a a)

theorem proof_comp {a b c : Nat} (hab : CGB2Proof (cI a b)) (hbc : CGB2Proof (cI b c)) :
    CGB2Proof (cI a c) :=
  .mp (.mp (RestrictedImplication.composition implicationRules a b c).down hab) hbc

/-- Native falsity implies every numerical code, including the halt code. -/
theorem proof_explosion (x : Nat) : CGB2Proof (cI cF x) := by
  let t := cI cF cF
  have h₁ : CGB2Proof (cI (cI (cQ 0 x) cF) t) := .mp (proof_k t _) (proof_identity cF)
  have h₂ : CGB2Proof (cI (cI (cQ 0 t) cF) x) := .mp (.axA16 x t 0) (.gen 0 h₁)
  exact proof_comp (proof_k cF (cQ 0 t)) h₂

theorem proof_dne (x : Nat) : CGB2Proof (cI (cI (cI x cF) cF) x) :=
  proof_comp (RestrictedImplication.liftRight implicationRules ⟨proof_explosion x⟩ (cI x cF)).down
    (RestrictedImplication.peirce implicationRules x cF).down

/-- The reusable classical context calculus on native codes. Quantification
is the identity in this *propositional* interpretation; native quantified
formulas remain atoms. Its context rules do not introduce native quantifiers. -/
def propositionalLogic (P : Nat → Prop) (base : ∀ {p}, CGB2Proof p → P p)
    (mp : ∀ {a b}, P a → P (cI a b) → P b) : Generic.Logic Nat where
  imp := cI
  mem := cM
  eq := cE
  all := fun _ p => p
  bot := cF
  Prov := P
  mp := mp
  gen := fun _ {_} h => h
  k a b := base (proof_k a b)
  s a b c := base (proof_s a b c)
  peirce a b := base (RestrictedImplication.peirce implicationRules a b).down
  r2 _ a b := base (proof_identity (cI a b))
  h1 _ a := base (proof_dne a)
  universalVacuity _ _ _ h := h

private abbrev logic := propositionalLogic CGB2Proof (fun h => h) (fun a h => .mp h a)

/-- The native gate entails its membership-congruence component. -/
theorem proof_A34 (a d h : Nat) (had : a ≠ d) (hah : a ≠ h) :
    CGB2Proof (cA34Q a d h) := by
  let A := cA34Q a d h
  let H := cCoreQ a d h
  let VM := cVMQ a d h
  have clash : logic.Ctx [A, logic.neg A] cF := .mp .head (Generic.Logic.Ctx.head.up A)
  have premise : logic.Ctx [logic.neg A] (cI VM (cI A H)) :=
    (clash.explosion H).deduction.lift VM
  exact (Generic.Logic.Ctx.mp premise (.thm (.axG a d h had hah))).byContra.empty

/-- Negating native `E` supplies both directional membership implications.
This is a syntactic theorem and does not interpret `E` as actual inequality. -/
theorem proof_negativeEquality (a d h : Nat) (had : a ≠ d) (hah : a ≠ h) :
    CGB2Proof (cI (cI (cE d h) cF)
      (cI (cI (cQ a (cI (cM a h) (cM a d)))
        (cI (cQ a (cI (cM h a) (cM d a))) cF)) cF)) := by
  let A := cQ a (cI (cM a h) (cM a d))
  let B := cQ a (cI (cM h a) (cM d a))
  have imp : logic.Ctx [cI A (cI B cF), cI (cE d h) cF] (cE d h) :=
    .mp .head (.thm (proof_A34 a d h had hah))
  exact (Generic.Logic.Ctx.mp imp (Generic.Logic.Ctx.head.up _)).deduction.deduction.empty

end OpenTuring.Calculus.CGB2
