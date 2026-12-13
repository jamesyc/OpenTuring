/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under the Apache License, Version 2.0. See OpenTuring/NOTICE.md.
-/
module
public import OpenTuring.Calculus.CGB2.Internal.Operations
public import OpenTuring.Calculus.CGB2.AxiomProgram.Blocks

/-! Execution of the axiom blocks over an arbitrary model of PA. -/
@[expose] public section
namespace OpenTuring.Calculus.CGB2.AxiomProgram
open _root_.FirstOrder _root_.FirstOrder.Language
open OpenTuring.Arithmetic.Model

set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

noncomputable abbrev modelAxOps (A : Type) [L_arith.Structure A] : AxOps A :=
  ⟨zeroA A, (fun x => addA A x (ofNatA A 1)), addA A, fstC A, sndC A, cISwA A⟩

noncomputable abbrev axSymStepNormA {A : Type} [L_arith.Structure A] :=
  @stepNormal A (Classical.decEq A) (modelAxOps A)

noncomputable abbrev axSymExecA {A : Type} [L_arith.Structure A] :=
  @execute A (Classical.decEq A) (modelAxOps A)

variable {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA)
include hPA

private theorem pa_cIA_add_one (x y : A) : addA A (cISwA A x y) (ofNatA A 1) = cQSwA A y x := by
  simp only [cISwA, cQSwA, pa_add_assoc hPA, pa_ofNat_add hPA]

private theorem pa_cQA_add_one (y x : A) : addA A (cQSwA A y x) (ofNatA A 1) = cMSwA A x y := by
  simp only [cQSwA, cMSwA, pa_add_assoc hPA, pa_ofNat_add hPA]

private theorem pa_cMA_add_one (x y : A) : addA A (cMSwA A x y) (ofNatA A 1) = cESwA A x y := by
  simp only [cMSwA, cESwA, pa_add_assoc hPA, pa_ofNat_add hPA]

private theorem pa_zero_add_two_cFA : addA A (addA A (zeroA A) (ofNatA A 1)) (ofNatA A 1) = cFA A :=
  by
  rw [pa_zero_add hPA, pa_ofNat_add hPA]; rfl

private theorem axTk1_exec (np t w a d h pl : A) (stk0 : List A) :
    let p1 := unpairC A pl
    let p2 := unpairC A p1.2
    let d2 := addA A d p2.1
    let h2 := addA A h p1.1
    axSymExecA axTk1 ⟨np, t, stk0, w, a, d, h, zeroA A, zeroA A, pl⟩ =
      some (.norm, ⟨np, cAxA7SwA A a d2 h2 d, cQSwA A d h :: t :: stk0, w, a, d2, h2,
        zeroA A, zeroA A, p2.2⟩) := by
  exact @Blocks.run1 A (Classical.decEq A) (modelAxOps A)
    (cQSwA A)
    (pa_cIA_add_one hPA)
    np t w a d h pl stk0

private theorem axTk2_exec (np t w a d2 h2 p22 : A) (stk1 : List A) :
    axSymExecA axTk2 ⟨np, t, stk1, w, a, d2, h2, zeroA A, zeroA A, p22⟩ =
      some (.norm, ⟨np, cAxA2SwA A d2 h2, t :: stk1, w, a, d2, h2, zeroA A, zeroA A, p22⟩) := by
  simpa only [cAxA2SwA, modelAxOps, pa_zero_add_two_cFA hPA] using
    @Blocks.run2 A (Classical.decEq A) (modelAxOps A)
    (cQSwA A) (cMSwA A) (cESwA A)
    (pa_cIA_add_one hPA) (pa_cQA_add_one hPA) (pa_cMA_add_one hPA)
    np t w a d2 h2 p22 stk1

private theorem axTk3_exec (np t w a d2 h2 p22 : A) (stk2 : List A) :
    axSymExecA axTk3 ⟨np, t, stk2, w, a, d2, h2, zeroA A, zeroA A, p22⟩ =
      some (.norm, ⟨np, cAxA5'SwA A a d2 h2, t :: stk2, w, a, d2, h2, zeroA A, zeroA A, p22⟩) := by
  exact @Blocks.run3 A (Classical.decEq A) (modelAxOps A)
    (cQSwA A)
    (pa_cIA_add_one hPA)
    np t w a d2 h2 p22 stk2

private theorem axTk4a_exec (np t w a d2 h2 p22 : A) (stk3 : List A) :
    axSymExecA axTk4a ⟨np, t, stk3, w, a, d2, h2, zeroA A, zeroA A, p22⟩ =
      some (.norm, ⟨np, cQSwA A h2 (cISwA A (cISwA A (cQSwA A h2 a) (cFA A)) d2), t :: stk3,
        w, a, d2, h2, zeroA A, zeroA A, p22⟩) := by
  simpa only [modelAxOps, pa_zero_add_two_cFA hPA] using
    @Blocks.run4a A (Classical.decEq A) (modelAxOps A)
    (cQSwA A)
    (pa_cIA_add_one hPA)
    np t w a d2 h2 p22 stk3

private theorem axTk4b_exec (np a16l w a d2 h2 p22 : A) (stk4 : List A) :
    axSymExecA axTk4b ⟨np, a16l, stk4, w, a, d2, h2, zeroA A, zeroA A, p22⟩ =
      some (.norm, ⟨np, cISwA A a16l (cISwA A (cISwA A (cQSwA A h2 d2) (cFA A)) a), stk4,
        w, a, d2, h2, zeroA A, zeroA A, p22⟩) := by
  simpa only [modelAxOps, pa_zero_add_two_cFA hPA] using
    @Blocks.run4b A (Classical.decEq A) (modelAxOps A)
    (cQSwA A)
    (pa_cIA_add_one hPA)
    np a16l w a d2 h2 p22 stk4

private theorem axTk5_exec (np t w a d2 h2 p22 : A) (stk4 : List A) :
    axSymExecA axTk5 ⟨np, t, stk4, w, a, d2, h2, zeroA A, zeroA A, p22⟩ =
      some (.norm, ⟨np, cVMQSwA A a d2 h2, t :: stk4, w, a, d2, h2, zeroA A, zeroA A, p22⟩) := by
  exact @Blocks.run5 A (Classical.decEq A) (modelAxOps A)
    (cQSwA A) (cMSwA A)
    (pa_cIA_add_one hPA) (pa_cQA_add_one hPA)
    np t w a d2 h2 p22 stk4

private theorem axTk6a_exec (np t w a d2 h2 p22 : A) (stk5 : List A) :
    axSymExecA axTk6a ⟨np, t, stk5, w, a, d2, h2, zeroA A, zeroA A, p22⟩ =
      some (.norm, ⟨np, cQSwA A a (cISwA A (cMSwA A a h2) (cMSwA A a d2)), t :: stk5,
        w, a, d2, h2, zeroA A, zeroA A, p22⟩) := by
  exact @Blocks.run6a A (Classical.decEq A) (modelAxOps A)
    (cQSwA A) (cMSwA A)
    (pa_cIA_add_one hPA) (pa_cQA_add_one hPA)
    np t w a d2 h2 p22 stk5

private theorem axTk6b_exec (np a3q w a d2 h2 p22 : A) (stk6 : List A) :
    axSymExecA axTk6b ⟨np, a3q, stk6, w, a, d2, h2, zeroA A, zeroA A, p22⟩ =
      some (.norm,
        ⟨np, cISwA A a3q (cISwA A (cQSwA A a (cISwA A (cMSwA A h2 a) (cMSwA A d2 a))) (cFA A)),
        stk6,
        w, a, d2, h2, zeroA A, zeroA A, p22⟩) := by
  simpa only [modelAxOps, pa_zero_add_two_cFA hPA] using
    @Blocks.run6b A (Classical.decEq A) (modelAxOps A)
    (cQSwA A) (cMSwA A)
    (pa_cIA_add_one hPA) (pa_cQA_add_one hPA)
    np a3q w a d2 h2 p22 stk6

private theorem axTk6c_exec (np a34p w a d2 h2 p22 : A) (stk6 : List A) :
    axSymExecA axTk6c ⟨np, a34p, stk6, w, a, d2, h2, zeroA A, zeroA A, p22⟩ =
      some (.norm, ⟨np, cISwA A a34p (cESwA A d2 h2), stk6, w, a, d2, h2, zeroA A, zeroA A, p22⟩) :=
        by
  exact @Blocks.run6c A (Classical.decEq A) (modelAxOps A)
    (cQSwA A) (cMSwA A) (cESwA A)
    (pa_cIA_add_one hPA) (pa_cQA_add_one hPA) (pa_cMA_add_one hPA)
    np a34p w a d2 h2 p22 stk6

private theorem axTk7_exec (np t w a d2 h2 p22 : A) (stk6 : List A) :
    axSymExecA axTk7 ⟨np, t, stk6, w, a, d2, h2, zeroA A, zeroA A, p22⟩ =
      some (.norm, ⟨np, cHBSwA A a h2, t :: stk6, w, a, d2, h2, zeroA A, zeroA A, p22⟩) := by
  simpa only [cHBSwA, modelAxOps, pa_zero_add_two_cFA hPA] using
    @Blocks.run7 A (Classical.decEq A) (modelAxOps A)
    (cQSwA A) (cMSwA A)
    (pa_cIA_add_one hPA) (pa_cQA_add_one hPA)
    np t w a d2 h2 p22 stk6

private theorem axTk8_exec (np t w a d2 h2 p22 : A) (stk7 : List A) :
    axSymExecA axTk8 ⟨np, t, stk7, w, a, d2, h2, zeroA A, zeroA A, p22⟩ =
      some (.norm, ⟨np, cSubQSwA A a d2 h2, a :: t :: stk7, w, a, d2, h2, zeroA A, zeroA A, p22⟩) :=
        by
  exact @Blocks.run8 A (Classical.decEq A) (modelAxOps A)
    (cQSwA A) (cMSwA A)
    (pa_cIA_add_one hPA) (pa_cQA_add_one hPA)
    np t w a d2 h2 p22 stk7

private theorem axTk10_exec (np hb subq w a d2 h2 p22 : A) (stk7 : List A) :
    axSymExecA axTk10 ⟨np, hb, subq :: a :: stk7, w, a, d2, h2, zeroA A, zeroA A, p22⟩ =
      some (.norm, ⟨np, cQSwA A d2 (cISwA A a (cISwA A (cQSwA A d2 (cISwA A subq hb)) (cFA A))),
        stk7, w, a, d2, h2, zeroA A, zeroA A, p22⟩) := by
  simpa only [modelAxOps, pa_zero_add_two_cFA hPA] using
    @Blocks.run10 A (Classical.decEq A) (modelAxOps A)
    (cQSwA A)
    (pa_cIA_add_one hPA)
    np hb w a d2 h2 p22 subq a stk7

private theorem axTk11_exec (np hs hb a34q vmq w a d2 h2 p22 : A) (stk5 : List A) :
    axSymExecA axTk11 ⟨np, hs, hb :: a34q :: vmq :: stk5, w, a, d2, h2, zeroA A, zeroA A, p22⟩ =
      some (.norm, ⟨np,
        cISwA A (cISwA A vmq (cISwA A a34q (cQSwA A a (cISwA A hb (cISwA A (cQSwA A h2 (cISwA A hs
          (cMSwA A a h2))) (cFA A)))))) (cFA A),
        stk5, w, zeroA A, d2, h2, a, a, p22⟩) := by
  simpa only [modelAxOps, pa_zero_add_two_cFA hPA] using
    @Blocks.run11 A (Classical.decEq A) (modelAxOps A)
    (cQSwA A) (cMSwA A)
    (pa_cIA_add_one hPA) (pa_cQA_add_one hPA)
    np hs w a d2 h2 p22 hb a34q vmq stk5

omit hPA in
private theorem axSymExecA_append (xs ys : List AxAtom) (live : xs.all (· != .gate) = true)
    (s : AxState A) :
    axSymExecA (xs ++ ys) s =
      (axSymExecA xs s).bind fun result => axSymExecA ys result.2 :=
  @execute_append A (Classical.decEq A) (modelAxOps A) xs ys live s

open Classical in
theorem execute_gate (np t w a d h pl : A) :
    let p1 := unpairC A pl
    let p2 := unpairC A p1.2
    let d2 := addA A d p2.1
    let h2 := addA A h p1.1
    let stk5 := [cAxA16SwA A a d2 h2, cAxA5'SwA A a d2 h2, cAxA2SwA A d2 h2,
      cAxA7SwA A a d2 h2 d, cQSwA A d h, t]
    let t' := if a = h2 then zeroA A else cAxGSwA A a d2 h2
    axSymExecA axTokensGate ⟨np, t, [], w, a, d, h, zeroA A, zeroA A, pl⟩ =
      some (if a = d2 then .norm else .brk 1, ⟨np, t', stk5, w, zeroA A, zeroA A, zeroA A, zeroA A,
        zeroA A, p2.2⟩) := by
  dsimp only
  rw [axTokensGate, axTokensBody]
  simp only [List.append_assoc]
  rw [axSymExecA_append axTk1 _ (by decide), axTk1_exec hPA, Option.bind_some]
  rw [axSymExecA_append axTk2 _ (by decide), axTk2_exec hPA, Option.bind_some]
  rw [axSymExecA_append axTk3 _ (by decide), axTk3_exec hPA, Option.bind_some]
  rw [axSymExecA_append axTk4a _ (by decide), axTk4a_exec hPA, Option.bind_some]
  rw [axSymExecA_append axTk4b _ (by decide), axTk4b_exec hPA, Option.bind_some]
  rw [axSymExecA_append axTk5 _ (by decide), axTk5_exec hPA, Option.bind_some]
  rw [axSymExecA_append axTk6a _ (by decide), axTk6a_exec hPA, Option.bind_some]
  rw [axSymExecA_append axTk6b _ (by decide), axTk6b_exec hPA, Option.bind_some]
  rw [axSymExecA_append axTk6c _ (by decide), axTk6c_exec hPA, Option.bind_some]
  rw [axSymExecA_append axTk7 _ (by decide), axTk7_exec hPA, Option.bind_some]
  rw [axSymExecA_append axTk8 _ (by decide), axTk8_exec hPA, Option.bind_some]
  rw [axSymExecA_append axTk9 _ (by decide), axTk9, axTk7_exec hPA, Option.bind_some]
  rw [axSymExecA_append axTk10 _ (by decide), axTk10_exec hPA, Option.bind_some]
  rw [axSymExecA_append axTk11 _ (by decide), axTk11_exec hPA, Option.bind_some]
  dsimp only [axSymExecA, execute, modelAxOps]
  rw [ite_eq_left ⟨rfl, rfl⟩]
  rfl

end OpenTuring.Calculus.CGB2.AxiomProgram
