module
public import OpenTuring.Calculus.SevenHead.Generic.Logic

/-! Recover A16 when the disjunction inside a universal is written
as (p → a) → a. This requires proving monotonicity before rewriting
the disjunction. No commutation of distinct quantifiers is assumed. -/
@[expose] public section
namespace OpenTuring.Calculus.CGB2
open OpenTuring.Calculus.SevenHead.Generic

variable {X : Type*}

/-- S supplies classical propositional reasoning. Q is the actual binder
at a single fixed label, distinct from the context calculus's binder. -/
structure Distribution (S : Logic X) (Q : X → X) : Prop where
  gen {p} : S.Prov p → S.Prov (Q p)
  rule (a h) : S.Prov (S.imp (Q (S.imp (S.imp (Q h) a) a)) (S.imp (S.neg (Q a)) h))

namespace Distribution
variable {S : Logic X} {Q : X → X} (D : Distribution S Q)
local infixr:60 " ⟹ " => S.imp
include D

theorem exists_all (a : X) : S.Prov (S.neg (Q (S.neg (Q a))) ⟹ a) := by
  have step : S.Ctx [Q a, Q a ⟹ S.neg (Q a)] (S.neg (Q a)) :=
    .mp .head (Logic.Ctx.head.up _)
  exact S.mp (D.gen (Logic.Ctx.mp .head step).deduction.deduction.empty)
    (D.rule (S.neg (Q a)) a)

theorem mono {a b : X} (h : S.Prov (a ⟹ b)) : S.Prov (Q a ⟹ Q b) := by
  let U := Q (S.neg (Q a))
  have left : S.Ctx [U, U ⟹ b] b := .mp .head (Logic.Ctx.head.up _)
  have right : S.Ctx [S.neg U, U ⟹ b] b := .mp (.mp .head (.thm (D.exists_all a))) (.thm h)
  have prem := (Logic.Ctx.byCases U left right).deduction.empty
  have contra := S.mp (D.gen prem) (D.rule b (S.neg (Q a)))
  have na : S.Ctx [S.neg (Q b),Q a] (S.neg (Q a)) := .mp .head (.thm contra)
  exact (Logic.Ctx.mp (Logic.Ctx.head.up _) na).byContra.deduction.empty

/-- An invariant under a label has an invariant negation. Only the
single-label distribution rule is needed. -/
theorem neg_invariant {a : X} (h : S.Prov (a ⟹ Q a)) :
    S.Prov (S.neg a ⟹ Q (S.neg a)) := by
  have ha : S.Ctx [S.neg (Q (S.neg (Q a))), S.neg a] a :=
    .mp .head (.thm (D.exists_all a))
  have step : S.Ctx [S.neg a] (Q (S.neg (Q a))) :=
    (Logic.Ctx.mp ha (Logic.Ctx.head.up _)).byContra
  exact (step.mp (.thm (D.mono (S.mp h (S.contraposition a (Q a)))))).deduction.empty

/-- Close invariance under implication without using exchange of binders. -/
theorem imp_invariant {a b : X} (ha : S.Prov (a ⟹ Q a)) (hb : S.Prov (b ⟹ Q b)) :
    S.Prov ((a ⟹ b) ⟹ Q (a ⟹ b)) := by
  have hit : S.Ctx [a, a ⟹ b] b := .mp .head (Logic.Ctx.head.up _)
  have yes := (hit.mp (.thm hb)).mp (.thm (D.mono (S.k b a)))
  have contra : S.Ctx [a, S.neg a] S.bot := .mp .head (Logic.Ctx.head.up _)
  have no : S.Ctx [S.neg a, a ⟹ b] (Q (a ⟹ b)) :=
    .mp (.mp .head (.thm (D.neg_invariant ha)))
      (.thm (D.mono (contra.explosion b).deduction.deduction.empty))
  exact (Logic.Ctx.byCases a yes no).deduction.empty

/-- Invariance of a conditional lets a refutation of its conclusion
pass under the binder, provided the premise holds. -/
theorem guarded {a b p : X} (guard : S.Prov ((a ⟹ b) ⟹ Q (a ⟹ b)))
    (step : S.Prov (S.neg b ⟹ p)) : S.Prov (S.neg b ⟹ a ⟹ Q p) := by
  have hit : S.Ctx [a ⟹ b, a, S.neg b] b := .mp (Logic.Ctx.head.up _) .head
  have no := (hit.mp ((Logic.Ctx.head.up _).up _)).deduction
  have drop : S.Ctx [b, S.neg (a ⟹ b)] S.bot :=
    .mp (Logic.Ctx.head.lift a) (Logic.Ctx.head.up _)
  have out := drop.deduction.mp (.thm step)
  exact ((no.mp (.thm (D.neg_invariant guard))).mp
    (.thm (D.mono out.deduction.empty))).deduction.deduction.empty

/-- The guarded rule already preserves failure of b when a holds.
It suffices to handle failure of b under the opposite guard. -/
theorem unguard {a b : X} (guard : S.Prov ((a ⟹ b) ⟹ Q (a ⟹ b)))
    (rest : S.Prov (S.neg a ⟹ S.neg b ⟹ Q (S.neg b))) :
    S.Prov (b ⟹ Q b) := by
  have yes : S.Ctx [a, S.neg b] (Q (S.neg b)) :=
    .mp .head (.mp (Logic.Ctx.head.up _) (.thm (D.guarded guard (S.identity _))))
  have other : S.Ctx [S.neg a, S.neg b] (Q (S.neg b)) :=
    .mp (Logic.Ctx.head.up _) (.mp .head (.thm rest))
  have inv := D.neg_invariant (Logic.Ctx.byCases a yes other).deduction.empty
  have intro : S.Ctx [S.neg b,b] S.bot := .mp (Logic.Ctx.head.up _) .head
  exact ((intro.deduction.mp (.thm inv)).mp (.thm (D.mono (S.dne b)))).deduction.empty

/-- If Q rules out a universal premise, invariance of a conditional
with that premise is enough to derive the conditional. -/
theorem conditional {a b : X} (h : S.Prov ((a ⟹ b) ⟹ Q (a ⟹ b)))
    (refute : S.Prov (S.neg (Q a))) : S.Prov (a ⟹ b) := by
  have project : S.Ctx [S.neg (a ⟹ b)] a := by
    have contra : S.Ctx [a, S.neg a, S.neg (a ⟹ b)] S.bot :=
      .mp .head (Logic.Ctx.head.up _)
    exact (Logic.Ctx.mp (contra.explosion b).deduction (Logic.Ctx.head.up _)).byContra
  have qa : S.Ctx [S.neg (a ⟹ b)] (Q a) :=
    .mp (.mp .head (.thm (D.neg_invariant h))) (.thm (D.mono project.deduction.empty))
  exact (Logic.Ctx.mp qa (.thm refute)).byContra.empty

theorem a16 (a b : X) :
    S.Prov (Q (S.neg (Q a) ⟹ b) ⟹ S.neg (Q b) ⟹ a) := by
  have l : S.Ctx [Q a, Q a ⟹ b, S.neg (Q a) ⟹ b] b := .mp .head (Logic.Ctx.head.up _)
  have r : S.Ctx [S.neg (Q a), Q a ⟹ b, S.neg (Q a) ⟹ b] b :=
    .mp .head ((Logic.Ctx.head.up _).up _)
  have push := D.mono (Logic.Ctx.byCases (Q a) l r).deduction.deduction.empty
  have result : S.Ctx [Q (S.neg (Q a) ⟹ b)] (S.neg (Q b) ⟹ a) :=
    .mp (.mp .head (.thm push)) (.thm (D.rule b a))
  exact result.deduction.empty

/-- Lift modus ponens without assuming that different binders commute. -/
theorem forall_mp (a b : X) : S.Prov (Q (a ⟹ b) ⟹ Q a ⟹ Q b) := by
  let U := Q a
  let V := Q (a ⟹ b)
  let R := U ⟹ S.neg V
  have push (p : X) : S.Prov (S.neg p ⟹ Q (S.neg (Q p))) := by
    have hp : S.Ctx [S.neg (Q (S.neg (Q p))), S.neg p] p := .mp .head (.thm (D.exists_all p))
    exact (Logic.Ctx.mp hp (Logic.Ctx.head.up _)).byContra.deduction.empty
  have first : S.Prov (S.neg a ⟹ Q R) := by
    have r : S.Ctx [U, S.neg U] (S.neg V) :=
      (Logic.Ctx.mp .head (Logic.Ctx.head.up _)).explosion _
    exact ((Logic.Ctx.mp .head (.thm (push a))).mp
      (.thm (D.mono r.deduction.deduction.empty))).deduction.empty
  have second : S.Prov (S.neg (a ⟹ b) ⟹ Q R) :=
    ((Logic.Ctx.mp .head (.thm (push (a ⟹ b)))).mp (.thm (D.mono (S.k (S.neg V) U)))).deduction.empty
  have result : S.Prov (S.neg (Q R) ⟹ b) := by
    have pa : S.Ctx [S.neg a, S.neg (Q R)] (Q R) := .mp .head (.thm first)
    have a' : S.Ctx [S.neg (Q R)] a := (pa.mp (Logic.Ctx.head.up _)).byContra
    have pab : S.Ctx [S.neg (a ⟹ b), S.neg (Q R)] (Q R) := .mp .head (.thm second)
    exact (a'.mp (pab.mp (Logic.Ctx.head.up _)).byContra).deduction.empty
  have contra := S.mp (D.gen result) (D.a16 R b)
  have r : S.Ctx [S.neg (Q b), U, V] R := .mp .head (.thm contra)
  have u : S.Ctx [S.neg (Q b), U, V] U := .hyp (by simp)
  have v : S.Ctx [S.neg (Q b), U, V] V := .hyp (by simp)
  exact (v.mp (u.mp r)).byContra.deduction.deduction.empty

end Distribution
end OpenTuring.Calculus.CGB2
