module

/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under the Apache License, Version 2.0. See OpenTuring/NOTICE.md.
-/
public import OpenTuring.ClassicalProof.Propositional
public import OpenTuring.ClassicalProof.Named.Syntax
public meta import Lean.Elab.Tactic

/-!
# Propositional tautology tactic for `ND` (`OpenTuring.ClassicalProof.Named.Tautology`)

Kalmár-style completeness of `ND` for classical propositional logic over arbitrary atoms,
plus a small reflection tactic `taut` closing goals `ND Ax Γ φ` whenever `φ` is a propositional
tautology in its maximal non-propositional subformulas (`eq`, `mem`, `all`, opaque terms).
-/

@[expose] public section

namespace OpenTuring.ClassicalProof.Named


open OpenTuring.ClassicalProof (PF)
namespace PF
open OpenTuring.ClassicalProof.PF

def interp (as : List FOFormula) : PF → FOFormula
  | atom i => as.getD i .bot
  | bot => .bot
  | imp a b => .imp (interp as a) (interp as b)

def lit (as : List FOFormula) (i : Nat) (b : Bool) : FOFormula :=
  cond b (as.getD i .bot) (.not (as.getD i .bot))

def ctx (as : List FOFormula) (v : Nat → Bool) : Nat → List FOFormula
  | 0 => []
  | k + 1 => lit as k (v k) :: ctx as v k

theorem mem_ctx (as : List FOFormula) (v : Nat → Bool) (i : Nat) :
    ∀ k, i < k → lit as i (v i) ∈ ctx as v k
  | 0, h => absurd h (Nat.not_lt_zero i)
  | k + 1, h => by
    simp only [ctx]
    if hik : i = k then subst hik; exact List.Mem.head _
    else exact List.Mem.tail _ (mem_ctx as v i k (by omega))

theorem ctx_congr (as : List FOFormula) {v v' : Nat → Bool} :
    ∀ k, (∀ i, i < k → v i = v' i) → ctx as v k = ctx as v' k
  | 0, _ => rfl
  | k + 1, h => by
    simp only [ctx]
    rw [h k (Nat.lt_succ_self k), ctx_congr as k (fun i hi => h i (by omega))]

theorem kalmar {Ax : FOFormula → Prop} (as : List FOFormula) (v : Nat → Bool) (k : Nat) :
    ∀ p : PF, atomsLt k p = true →
      ND Ax (ctx as v k) (cond (eval v p) (interp as p) (.not (interp as p)))
  | atom i, h => by
    have hi : i < k := Nat.le_of_ble_eq_true h
    exact .hyp (mem_ctx as v i k hi)
  | bot, _ => ND.id .bot
  | imp a b, h => by
    have ⟨ha, hb⟩ := atomsLt_imp h
    have iha := kalmar (Ax := Ax) as v k a ha
    have ihb := kalmar (Ax := Ax) as v k b hb
    simp only [eval, interp]
    cases hea : eval v a with
    | false =>
      rw [hea] at iha
      exact .impI (ND.absurd ND.hyp0 (ND.weaken1 iha))
    | true =>
      rw [hea] at iha
      cases heb : eval v b with
      | true =>
        rw [heb] at ihb
        exact .impI (ND.weaken1 ihb)
      | false =>
        rw [heb] at ihb
        exact ND.notI (ND.notE (ND.weaken1 ihb) (.impE ND.hyp0 (ND.weaken1 iha)))

theorem elim_step {Ax : FOFormula → Prop} (as : List FOFormula) (φ : FOFormula) (j : Nat)
    (h : ∀ v, ND Ax (ctx as v (j + 1)) φ) : ∀ v, ND Ax (ctx as v j) φ := by
  intro v
  have h1 := h (upd v j true)
  have h0 := h (upd v j false)
  simp only [ctx] at h1 h0
  have e1 : ctx as (upd v j true) j = ctx as v j :=
    ctx_congr as j (fun i hi => by simp only [upd]; rw [ite_eq_right (Nat.ne_of_lt hi)])
  have e0 : ctx as (upd v j false) j = ctx as v j :=
    ctx_congr as j (fun i hi => by simp only [upd]; rw [ite_eq_right (Nat.ne_of_lt hi)])
  rw [e1] at h1
  rw [e0] at h0
  simp only [upd, lit, cond] at h1 h0
  exact ND.byCases h1 h0

theorem taut_sound {Ax : FOFormula → Prop} {Γ : List FOFormula} (p : PF) (as : List FOFormula)
    (n : Nat) (h : (atomsLt n p && check p n (fun _ => false)) = true) :
    ND Ax Γ (interp as p) := by
  simp only [Bool.and_eq_true] at h
  have hval := check_spec p n _ h.2
  have top : ∀ v, ND Ax (ctx as v n) (interp as p) := by
    intro v
    let v'' : Nat → Bool := fun i => if i < n then v i else false
    have hc : ctx as v n = ctx as v'' n :=
      ctx_congr as n (fun i hi => by simp only [v'']; rw [ite_eq_left hi])
    have he : eval v'' p = true :=
      hval v'' (fun i hi => by simp only [v'']; rw [ite_eq_right (Nat.not_lt.mpr hi)])
    have hk := kalmar (Ax := Ax) as v'' n p h.1
    rw [he] at hk
    rw [hc]; exact hk
  have down : ∀ m, m ≤ n → ∀ v, ND Ax (ctx as v (n - m)) (interp as p) := by
    intro m
    induction m with
    | zero => intro _; simpa using top
    | succ m ih =>
      intro hm
      have hnm : n - m = (n - (m + 1)) + 1 := by omega
      have := ih (by omega)
      rw [hnm] at this
      exact elim_step as _ _ this
  have h0 := down n (Nat.le_refl n) (fun _ => false)
  rw [Nat.sub_self] at h0
  exact ND.weakenNil h0

end PF

/-! ## Reflection tactic `taut` -/

open Lean Meta Elab Tactic in
meta def reifyPF : Nat → Expr → StateT (Array Expr) MetaM Expr
  | 0, _ => throwError "taut: fuel exhausted"
  | fuel + 1, e => do
    let e ← whnfR e
    if e.isAppOfArity ``FOFormula.imp 2 then
      let a ← reifyPF fuel (e.getArg! 0)
      let b ← reifyPF fuel (e.getArg! 1)
      return mkApp2 (mkConst ``OpenTuring.ClassicalProof.PF.imp) a b
    else if e.isConstOf ``FOFormula.bot then
      return mkConst ``OpenTuring.ClassicalProof.PF.bot
    else
      let atoms ← get
      let mut idx : Option Nat := none
      for i in [0:atoms.size] do
        if idx.isNone then
          if ← withReducible (isDefEq atoms[i]! e) then
            idx := some i
      match idx with
      | some i => return mkApp (mkConst ``OpenTuring.ClassicalProof.PF.atom) (mkNatLit i)
      | none =>
        set (atoms.push e)
        return mkApp (mkConst ``OpenTuring.ClassicalProof.PF.atom) (mkNatLit atoms.size)

open Lean Meta Elab Tactic in
scoped elab "taut" : tactic => do
  let goal ← getMainGoal
  goal.withContext do
    let ty ← instantiateMVars (← whnfR (← goal.getType))
    unless ty.isAppOfArity ``ND 3 do
      throwError "taut: goal is not `ND Ax Γ φ`"
    let ax := ty.getArg! 0
    let gam := ty.getArg! 1
    let phi := ty.getArg! 2
    let (p, atoms) ← (reifyPF 10000 phi).run #[]
    let n := atoms.size
    let asList ← mkListLit (mkConst ``FOFormula) atoms.toList
    let hTy ← mkEq (mkApp2 (mkConst ``Bool.and)
        (mkApp2 (mkConst ``OpenTuring.ClassicalProof.PF.atomsLt) (mkNatLit n) p)
        (mkApp3 (mkConst ``OpenTuring.ClassicalProof.PF.check) p (mkNatLit n)
          (.lam `x (mkConst ``Nat) (mkConst ``Bool.false) .default)))
      (mkConst ``Bool.true)
    let hPf := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)
    let pf := mkAppN (mkConst ``PF.taut_sound) #[ax, gam, p, asList, mkNatLit n, hPf]
    let pfTy ← inferType pf
    unless ← isDefEq pfTy ty do
      throwError "taut: reified skeleton does not match goal"
    let _ := hTy
    goal.assign pf

example {Ax : FOFormula → Prop} {Γ : List FOFormula} (A : FOFormula) (x y : Nat) :
    ND Ax Γ (.imp (.iff A (.or (.mem x y) (.mem x y))) (.iff A (.mem x y))) := by taut

example {Ax : FOFormula → Prop} {Γ : List FOFormula} (A B C : FOFormula) :
    ND Ax Γ (.imp (.and A (.imp A B)) (.imp (.imp B C) (.and C (.or A B)))) := by taut

end OpenTuring.ClassicalProof.Named
