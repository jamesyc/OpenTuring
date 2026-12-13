module
public import OpenTuring.Calculus.CGB2.Classical
@[expose] public section

namespace OpenTuring.Calculus.CGB2
open OpenTuring.Calculus.SevenHead.Generic

private abbrev P := propositionalLogic CGB2Proof (fun h => h) (fun a h => .mp h a)

/-- Native A16 entails `∃x ∀x p → p`. -/
theorem proof_exists_forall (x p : Nat) :
    CGB2Proof (cI (cI (cQ x (cI (cQ x p) cF)) cF) p) :=
  .mp (.axA16 p (cI (cQ x p) cF) x) (.gen x (proof_identity _))

/-- Implications can be lifted under actual native universal quantifiers. -/
theorem proof_forall_mono (x : Nat) {a b : Nat} (h : CGB2Proof (cI a b)) :
    CGB2Proof (cI (cQ x a) (cQ x b)) := by
  have step := proof_comp (proof_exists_forall x a) h
  have contra : CGB2Proof (cI (cI (cQ x b) cF) (cI (cQ x a) cF)) :=
    .mp (.axA16 (cI (cQ x a) cF) b x) (.gen x step)
  have na : P.Ctx [P.neg (cQ x b), cQ x a] (P.neg (cQ x a)) := .mp .head (.thm contra)
  exact (Logic.Ctx.mp (Logic.Ctx.head.up _) na).byContra.deduction.empty

private theorem neg_forall_neg_forall (x p : Nat) :
    CGB2Proof (cI (cI p cF) (cQ x (cI (cQ x p) cF))) := by
  have hp : P.Ctx [P.neg (cQ x (P.neg (cQ x p))), P.neg p] p :=
    .mp .head (.thm (proof_exists_forall x p))
  exact (Logic.Ctx.mp hp (Logic.Ctx.head.up _)).byContra.deduction.empty

/-- Quantified modus ponens follows from A16, without a quantifier axiom
added to the native calculus. -/
theorem proof_forall_distribution (x a b : Nat) :
    CGB2Proof (cI (cQ x (cI a b)) (cI (cQ x a) (cQ x b))) := by
  let U := cQ x a
  let V := cQ x (cI a b)
  let R := cI U (cI V cF)
  have first : CGB2Proof (cI (cI a cF) (cQ x R)) := by
    have r : P.Ctx [U, P.neg U] (P.neg V) :=
      (Logic.Ctx.mp .head (Logic.Ctx.head.up _)).explosion _
    exact proof_comp (neg_forall_neg_forall x a) (proof_forall_mono x r.deduction.deduction.empty)
  have second : CGB2Proof (cI (cI (cI a b) cF) (cQ x R)) :=
    proof_comp (neg_forall_neg_forall x (cI a b))
      (proof_forall_mono x (proof_k (P.neg V) U))
  have result : CGB2Proof (cI (P.neg (cQ x R)) b) := by
    have pa : P.Ctx [P.neg a, P.neg (cQ x R)] (cQ x R) := .mp .head (.thm first)
    have a' : P.Ctx [P.neg (cQ x R)] a :=
      (Logic.Ctx.mp pa (Logic.Ctx.head.up _)).byContra
    have pab : P.Ctx [P.neg (cI a b), P.neg (cQ x R)] (cQ x R) := .mp .head (.thm second)
    have ab' : P.Ctx [P.neg (cQ x R)] (cI a b) :=
      (Logic.Ctx.mp pab (Logic.Ctx.head.up _)).byContra
    exact (Logic.Ctx.mp a' ab').deduction.empty
  have contra : CGB2Proof (cI (P.neg (cQ x b)) R) := .mp (.axA16 R b x) (.gen x result)
  have r : P.Ctx [P.neg (cQ x b), U, V] R := .mp .head (.thm contra)
  have u : P.Ctx [P.neg (cQ x b), U, V] U := .hyp (by simp)
  have v : P.Ctx [P.neg (cQ x b), U, V] V := .hyp (by simp)
  exact (Logic.Ctx.mp v (.mp u r)).byContra.deduction.deduction.empty

/-- The shared context calculus instantiated with the actual numerical
implication, falsity and universal-quantifier constructors. -/
def proofLogic : Logic Nat := CommutingLogic.toLogic {
  imp := cI
  mem := cM
  eq := cE
  all := cQ
  bot := cF
  Prov := CGB2Proof
  mp a h := .mp h a
  gen := CGB2Proof.gen
  k := proof_k
  s := proof_s
  peirce a b := (OpenTuring.Calculus.SevenHead.RestrictedImplication.peirce implicationRules a b).down
  r2 := proof_forall_distribution
  h1 := proof_exists_forall
  h2 d a h := .axA5' a d h }

/-- Extend the reusable native logic to any proof predicate containing the
base calculus and closed under its two rules. -/
def extendLogic (P : Nat → Prop) (base : ∀ {p}, CGB2Proof p → P p)
    (mp : ∀ {a b}, P a → P (cI a b) → P b)
    (gen : ∀ x {a}, P a → P (cQ x a)) : Logic Nat := CommutingLogic.toLogic {
  toCodes := proofLogic.toCodes
  Prov := P
  mp := mp
  gen := gen
  k a b := base (proofLogic.k a b)
  s a b c := base (proofLogic.s a b c)
  peirce a b := base (proofLogic.peirce a b)
  r2 x a b := base (proofLogic.r2 x a b)
  h1 x a := base (proofLogic.h1 x a)
  h2 x y a := base (.axA5' y x a) }

end OpenTuring.Calculus.CGB2
