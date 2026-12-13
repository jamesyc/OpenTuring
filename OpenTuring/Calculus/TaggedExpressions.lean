/-
Copyright (c) 2026 James Chang

Use of this source code is governed by an MIT-style license that can be
found in the LICENSE file at the root of this repository.

SPDX-License-Identifier: MIT
-/
module
public import OpenTuring.Search.CounterExpressions
public import OpenTuring.Calculus.SevenHead.Generic.Codes

/-! Tagged formula constructors use the shared, arity-indexed counter-expression
syntax and natural-number evaluation. -/
@[expose] public section
namespace OpenTuring.Calculus.TaggedExpressions

open OpenTuring.Search.CounterExpressions
open OpenTuring.Calculus.SevenHead.Generic (Codes)

/-- Four constructor tags embedded in a caller-selected radix. -/
def expressionCodes {inputs : Nat} (radix : Nat) : Codes (CounterExpr inputs) :=
  ⟨.tagged radix 0, .tagged radix 1, .tagged radix 3, .tagged radix 2, .number 1⟩

end OpenTuring.Calculus.TaggedExpressions
