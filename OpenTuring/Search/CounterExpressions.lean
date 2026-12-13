/-
Copyright (c) 2026 James Chang

Use of this source code is governed by an MIT-style license that can be
found in the LICENSE file at the root of this repository.

SPDX-License-Identifier: MIT
-/
module
public import OpenTuring.Encoding.Pairing.Cantor

/-! Shared arity-indexed counter syntax, native evaluation, and syntactic closedness.
Arithmetic graphs and model evaluation are an additional import. -/
@[expose] public section
namespace OpenTuring.Search.CounterExpressions

inductive CounterExpr (inputs : Nat) where
  | input (source : Fin inputs)
  | number (n : Nat)
  | add (left right : CounterExpr inputs)
  | pair (left right : CounterExpr inputs)
  | first (p : CounterExpr inputs)
  | second (p : CounterExpr inputs)
  | scaled (factor : Nat) (x : CounterExpr inputs)
  | tagged (radix tag : Nat) (left right : CounterExpr inputs)
  | ifEqual (left right yes no : CounterExpr inputs)
  deriving DecidableEq, Repr

variable {inputs : Nat}

/-- A tagged pair with an explicit radix; the first logical argument is the right pairing field. -/
def taggedNat (radix tag a b : Nat) : Nat :=
  radix * OpenTuring.Encoding.Pairing.Cantor.pair b a + tag

def CounterExpr.eval (s : Fin inputs → Nat) : CounterExpr inputs → Nat
  | .input r => s r
  | .number n => n
  | .add a b => a.eval s + b.eval s
  | .pair a b => OpenTuring.Encoding.Pairing.Cantor.pair (a.eval s) (b.eval s)
  | .first p => (OpenTuring.Encoding.Pairing.Cantor.unpair (p.eval s)).1
  | .second p => (OpenTuring.Encoding.Pairing.Cantor.unpair (p.eval s)).2
  | .scaled factor a => factor * a.eval s
  | .tagged radix tag a b => taggedNat radix tag (a.eval s) (b.eval s)
  | .ifEqual a b yes no => if a.eval s = b.eval s then yes.eval s else no.eval s

/-- Closedness is a syntactic test; no natural-number evaluation is needed. -/
def CounterExpr.closed : CounterExpr inputs → Bool
  | .input _ => false
  | .number _ => true
  | .add a b | .pair a b | .tagged _ _ a b => a.closed && b.closed
  | .first a | .second a | .scaled _ a => a.closed
  | .ifEqual a b yes no => a.closed && b.closed && yes.closed && no.closed

end OpenTuring.Search.CounterExpressions
