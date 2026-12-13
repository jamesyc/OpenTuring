/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import OpenTuring.Arithmetic.Model.BinaryHistory
public import OpenTuring.Arithmetic.Model.Curried
public import OpenTuring.RegisterMachine.ModelArithmetic
public import ZF171.VM.TreeData

@[expose] public section

namespace ZF171.Internal

open ZF171.VM.TreeData

open FirstOrder.Language
open OpenTuring.RegisterMachine OpenTuring.Arithmetic.Model

/-- Initial canonical `ArithRMState` of `nativeLogicalRegisterProgram` inside `A`. -/
def arithRecordCanonicalState (A : Type) [L_arith.Structure A] :
    ArithRMState A registerCount registerProgramSize :=
  ArithRMState.ofNat A ⟨21, fun r => if r.val = 0 then 2 else 0⟩

end ZF171.Internal
