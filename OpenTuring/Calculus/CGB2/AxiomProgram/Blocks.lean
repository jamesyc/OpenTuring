/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under the Apache License, Version 2.0. See OpenTuring/NOTICE.md.
-/
module

public import OpenTuring.Calculus.CGB2.AxiomProgram.Interpreter

/-! Execution checkpoints for the enumerator's fixed AX token blocks. -/

@[expose] public section

namespace OpenTuring.Calculus.CGB2.AxiomProgram

def axTk1 : List AxAtom := [.ph, .pd, .opI, .inc1, .unpH, .pa, .pd, .opI, .a7Head, .pd, .pa,
    .opI, .ph, .pa, .opI, .opI, .opI]
def axTk2 : List AxAtom := [.pd, .ph, .opI, .inc1, .inc1, .inc1, .ph, .opI, .inc1, .p0,
    .inc1, .inc1, .opI]
def axTk3 : List AxAtom := [.ph, .pa, .opI, .inc1, .pd, .opI, .inc1, .ph, .pd, .opI, .inc1,
    .pa, .opI, .inc1, .opI]
def axTk4a : List AxAtom := [.pa, .ph, .opI, .inc1, .p0, .inc1, .inc1, .opI, .pd, .opI, .ph,
    .opI, .inc1]
def axTk4b : List AxAtom := [.pd, .ph, .opI, .inc1, .p0, .inc1, .inc1, .opI, .pa, .opI,
    .opI]
def axTk5 : List AxAtom := [.pd, .ph, .opI, .inc1, .inc1, .pd, .ph, .opI, .inc1, .inc1, .pa,
    .opI, .inc1, .opI]
def axTk6a : List AxAtom := [.pa, .ph, .opI, .inc1, .inc1, .pa, .pd, .opI, .inc1, .inc1,
    .opI, .pa, .opI, .inc1]
def axTk6b : List AxAtom := [.ph, .pa, .opI, .inc1, .inc1, .pd, .pa, .opI, .inc1, .inc1,
    .opI, .pa, .opI, .inc1, .p0, .inc1, .inc1, .opI, .opI]
def axTk6c : List AxAtom := [.pd, .ph, .opI, .inc1, .inc1, .inc1, .opI]
def axTk7 : List AxAtom := [.pa, .pa, .pa, .ph, .opI, .inc1, .inc1, .opI, .ph, .opI, .inc1,
    .p0, .inc1, .inc1, .opI, .opI, .ph, .opI, .inc1]
def axTk8 : List AxAtom := [.pa, .ph, .pa, .opI, .inc1, .inc1, .pd, .pa, .opI, .inc1, .inc1,
    .opI, .pa, .opI, .inc1]
def axTk9 : List AxAtom := axTk7
def axTk10 : List AxAtom := [.opI, .pd, .opI, .inc1, .p0, .inc1, .inc1, .opI, .opI, .pd,
    .opI, .inc1]
def axTk11 : List AxAtom := [.pa, .ph, .opI, .inc1, .inc1, .opI, .ph, .opI, .inc1, .p0,
    .inc1, .inc1, .opI, .opI, .pa, .opI, .inc1, .opI, .opI, .p0, .inc1, .inc1, .opI, .aToT]

def axTokensBody : List AxAtom :=
  axTk1 ++ axTk2 ++ axTk3 ++ axTk4a ++ axTk4b ++ axTk5 ++ axTk6a ++ axTk6b ++ axTk6c ++
  axTk7 ++ axTk8 ++ axTk9 ++ axTk10 ++ axTk11

def axTokensGate : List AxAtom := axTokensBody ++ [.gate]

namespace Blocks

open OpenTuring.RegisterMachine (ProgramTree)

variable {A : Type u} [DecidableEq A] (ops : AxOps A)

/-- Replay the first block using only the implication-to-quantifier tag change. -/
theorem run1 (quantified : A → A → A)
    (incImplies : ∀ x y, ops.inc (ops.implies x y) = quantified y x)
    (np t w a d h pl : A) (stk : List A) :
    let d' := ops.add d (ops.first (ops.second pl))
    let h' := ops.add h (ops.first pl)
    execute ops axTk1 ⟨np, t, stk, w, a, d, h, ops.zero, ops.zero, pl⟩ =
      some (.norm,
        ⟨np, ops.implies (ops.implies (ops.implies a d) d')
          (ops.implies (ops.implies d' a) (ops.implies h' a)),
          quantified d h :: t :: stk, w, a, d', h', ops.zero, ops.zero,
          ops.second (ops.second pl)⟩) := by
  simp only [axTk1, execute, stepNormal, eq_self, and_self, ite_true, Option.bind_some,
    incImplies]

theorem run2 (quantified member equal : A → A → A)
    (incImplies : ∀ x y, ops.inc (ops.implies x y) = quantified y x)
    (incQuantified : ∀ x y, ops.inc (quantified x y) = member y x)
    (incMember : ∀ x y, ops.inc (member x y) = equal x y)
    (np t w a d h pl : A) (stk : List A) :
    execute ops axTk2 ⟨np, t, stk, w, a, d, h, ops.zero, ops.zero, pl⟩ =
      some (.norm,
        ⟨np, (ops.implies (quantified h (equal d h)) (ops.inc (ops.inc ops.zero))), t :: stk, w, a, d, h, ops.zero, ops.zero, pl⟩) := by
  simp only [axTk2, execute, stepNormal, eq_self, and_self, ite_true, Option.bind_some,
    incImplies, incQuantified, incMember]

theorem run3 (quantified : A → A → A)
    (incImplies : ∀ x y, ops.inc (ops.implies x y) = quantified y x)
    (np t w a d h pl : A) (stk : List A) :
    execute ops axTk3 ⟨np, t, stk, w, a, d, h, ops.zero, ops.zero, pl⟩ =
      some (.norm,
        ⟨np, (ops.implies (quantified d (quantified a h)) (quantified a (quantified d h))), t :: stk, w, a, d, h, ops.zero, ops.zero, pl⟩) := by
  simp only [axTk3, execute, stepNormal, eq_self, and_self, ite_true, Option.bind_some,
    incImplies]

theorem run4a (quantified : A → A → A)
    (incImplies : ∀ x y, ops.inc (ops.implies x y) = quantified y x)
    (np t w a d h pl : A) (stk : List A) :
    execute ops axTk4a ⟨np, t, stk, w, a, d, h, ops.zero, ops.zero, pl⟩ =
      some (.norm,
        ⟨np, (quantified h (ops.implies (ops.implies (quantified h a) (ops.inc (ops.inc ops.zero))) d)), t :: stk, w, a, d, h, ops.zero, ops.zero, pl⟩) := by
  simp only [axTk4a, execute, stepNormal, eq_self, and_self, ite_true, Option.bind_some,
    incImplies]

theorem run4b (quantified : A → A → A)
    (incImplies : ∀ x y, ops.inc (ops.implies x y) = quantified y x)
    (np t w a d h pl : A) (stk : List A) :
    execute ops axTk4b ⟨np, t, stk, w, a, d, h, ops.zero, ops.zero, pl⟩ =
      some (.norm,
        ⟨np, (ops.implies t (ops.implies (ops.implies (quantified h d) (ops.inc (ops.inc ops.zero))) a)), stk, w, a, d, h, ops.zero, ops.zero, pl⟩) := by
  simp only [axTk4b, execute, stepNormal, eq_self, and_self, ite_true, Option.bind_some,
    incImplies]

theorem run5 (quantified member : A → A → A)
    (incImplies : ∀ x y, ops.inc (ops.implies x y) = quantified y x)
    (incQuantified : ∀ x y, ops.inc (quantified x y) = member y x)
    (np t w a d h pl : A) (stk : List A) :
    execute ops axTk5 ⟨np, t, stk, w, a, d, h, ops.zero, ops.zero, pl⟩ =
      some (.norm,
        ⟨np, (ops.implies (member d h) (quantified a (member d h))), t :: stk, w, a, d, h, ops.zero, ops.zero, pl⟩) := by
  simp only [axTk5, execute, stepNormal, eq_self, and_self, ite_true, Option.bind_some,
    incImplies, incQuantified]

theorem run6a (quantified member : A → A → A)
    (incImplies : ∀ x y, ops.inc (ops.implies x y) = quantified y x)
    (incQuantified : ∀ x y, ops.inc (quantified x y) = member y x)
    (np t w a d h pl : A) (stk : List A) :
    execute ops axTk6a ⟨np, t, stk, w, a, d, h, ops.zero, ops.zero, pl⟩ =
      some (.norm,
        ⟨np, (quantified a (ops.implies (member a h) (member a d))), t :: stk, w, a, d, h, ops.zero, ops.zero, pl⟩) := by
  simp only [axTk6a, execute, stepNormal, eq_self, and_self, ite_true, Option.bind_some,
    incImplies, incQuantified]

theorem run6b (quantified member : A → A → A)
    (incImplies : ∀ x y, ops.inc (ops.implies x y) = quantified y x)
    (incQuantified : ∀ x y, ops.inc (quantified x y) = member y x)
    (np t w a d h pl : A) (stk : List A) :
    execute ops axTk6b ⟨np, t, stk, w, a, d, h, ops.zero, ops.zero, pl⟩ =
      some (.norm,
        ⟨np, (ops.implies t (ops.implies (quantified a (ops.implies (member h a) (member d a))) (ops.inc (ops.inc ops.zero)))), stk, w, a, d, h, ops.zero, ops.zero, pl⟩) := by
  simp only [axTk6b, execute, stepNormal, eq_self, and_self, ite_true, Option.bind_some,
    incImplies, incQuantified]

theorem run6c (quantified member equal : A → A → A)
    (incImplies : ∀ x y, ops.inc (ops.implies x y) = quantified y x)
    (incQuantified : ∀ x y, ops.inc (quantified x y) = member y x)
    (incMember : ∀ x y, ops.inc (member x y) = equal x y)
    (np t w a d h pl : A) (stk : List A) :
    execute ops axTk6c ⟨np, t, stk, w, a, d, h, ops.zero, ops.zero, pl⟩ =
      some (.norm,
        ⟨np, (ops.implies t (equal d h)), stk, w, a, d, h, ops.zero, ops.zero, pl⟩) := by
  simp only [axTk6c, execute, stepNormal, eq_self, and_self, ite_true, Option.bind_some,
    incImplies, incQuantified, incMember]

theorem run7 (quantified member : A → A → A)
    (incImplies : ∀ x y, ops.inc (ops.implies x y) = quantified y x)
    (incQuantified : ∀ x y, ops.inc (quantified x y) = member y x)
    (np t w a d h pl : A) (stk : List A) :
    execute ops axTk7 ⟨np, t, stk, w, a, d, h, ops.zero, ops.zero, pl⟩ =
      some (.norm,
        ⟨np, (quantified h (ops.implies a (ops.implies (quantified h (ops.implies a (member a h))) (ops.inc (ops.inc ops.zero))))), t :: stk, w, a, d, h, ops.zero, ops.zero, pl⟩) := by
  simp only [axTk7, execute, stepNormal, eq_self, and_self, ite_true, Option.bind_some,
    incImplies, incQuantified]

theorem run8 (quantified member : A → A → A)
    (incImplies : ∀ x y, ops.inc (ops.implies x y) = quantified y x)
    (incQuantified : ∀ x y, ops.inc (quantified x y) = member y x)
    (np t w a d h pl : A) (stk : List A) :
    execute ops axTk8 ⟨np, t, stk, w, a, d, h, ops.zero, ops.zero, pl⟩ =
      some (.norm,
        ⟨np, (quantified a (ops.implies (member h a) (member d a))), a :: t :: stk, w, a, d, h, ops.zero, ops.zero, pl⟩) := by
  simp only [axTk8, execute, stepNormal, eq_self, and_self, ite_true, Option.bind_some,
    incImplies, incQuantified]

theorem run10 (quantified : A → A → A)
    (incImplies : ∀ x y, ops.inc (ops.implies x y) = quantified y x)
    (np t w a d h pl x0 x1 : A) (stk : List A) :
    execute ops axTk10 ⟨np, t, x0 :: x1 :: stk, w, a, d, h, ops.zero, ops.zero, pl⟩ =
      some (.norm,
        ⟨np, (quantified d (ops.implies x1 (ops.implies (quantified d (ops.implies x0 t)) (ops.inc (ops.inc ops.zero))))), stk, w, a, d, h, ops.zero, ops.zero, pl⟩) := by
  simp only [axTk10, execute, stepNormal, eq_self, and_self, ite_true, Option.bind_some,
    incImplies]

theorem run11 (quantified member : A → A → A)
    (incImplies : ∀ x y, ops.inc (ops.implies x y) = quantified y x)
    (incQuantified : ∀ x y, ops.inc (quantified x y) = member y x)
    (np t w a d h pl x0 x1 x2 : A) (stk : List A) :
    execute ops axTk11 ⟨np, t, x0 :: x1 :: x2 :: stk, w, a, d, h, ops.zero, ops.zero, pl⟩ =
      some (.norm,
        ⟨np, (ops.implies (ops.implies x2 (ops.implies x1 (quantified a (ops.implies x0 (ops.implies (quantified h (ops.implies t (member a h))) (ops.inc (ops.inc ops.zero))))))) (ops.inc (ops.inc ops.zero))), stk, w, ops.zero, d, h, a, a, pl⟩) := by
  simp only [axTk11, execute, stepNormal, eq_self, and_self, ite_true, Option.bind_some,
    incImplies, incQuantified]

end Blocks
end OpenTuring.Calculus.CGB2.AxiomProgram
