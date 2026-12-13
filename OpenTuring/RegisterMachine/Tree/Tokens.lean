/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import OpenTuring.RegisterMachine.Tree

/-! Tokenize a register tree using recognition before recursive descent. -/

@[expose] public section

namespace OpenTuring.RegisterMachine.ProgramTree

universe u

variable {R : Nat} {Token : Type u}

/-- A recognized subtree contributes one token. Otherwise a node concatenates
the tokens of its children, and an unrecognized leaf fails. -/
def tokenize (recognize : ProgramTree R → Option Token) : ProgramTree R → Option (List Token)
  | .leaf op => (recognize (.leaf op)).map fun token => [token]
  | .node n left right =>
    match recognize (.node n left right) with
    | some token => some [token]
    | none =>
      match tokenize recognize left, tokenize recognize right with
      | some xs, some ys => some (xs ++ ys)
      | _, _ => none

/-- Prove a property of successful tokenization by checking the recognizer
and the concatenation of results at an unrecognized node. -/
theorem tokenize_induction (recognize : ProgramTree R → Option Token)
    {P : ProgramTree R → List Token → Prop}
    (recognized : ∀ {tree token}, recognize tree = some token → P tree [token])
    (concatenate : ∀ {n left right xs ys}, recognize (.node n left right) = none →
      tokenize recognize left = some xs → tokenize recognize right = some ys →
      P left xs → P right ys → P (.node n left right) (xs ++ ys))
    {tree : ProgramTree R} {tokens : List Token}
    (parsed : tokenize recognize tree = some tokens) : P tree tokens := by
  induction tree generalizing tokens with
  | leaf op =>
    cases found : recognize (.leaf op) with
    | none => simp [tokenize, found] at parsed
    | some token =>
      have eq : [token] = tokens := by simpa [tokenize, found] using parsed
      subst tokens
      exact recognized found
  | node n left right ihl ihr =>
    cases found : recognize (.node n left right) with
    | some token =>
      have eq : [token] = tokens := by simpa [tokenize, found] using parsed
      subst tokens
      exact recognized found
    | none =>
      cases pl : tokenize recognize left <;> cases pr : tokenize recognize right <;>
        simp only [tokenize, found, pl, pr, Option.some.injEq, reduceCtorEq] at parsed
      subst tokens
      exact concatenate found pl pr (ihl pl) (ihr pr)

theorem tokenize_ne_nil {recognize : ProgramTree R → Option Token}
    {tree : ProgramTree R} {tokens : List Token} (parsed : tokenize recognize tree = some tokens) :
    tokens ≠ [] :=
  tokenize_induction (P := fun _ xs => xs ≠ []) recognize
    (fun _ => by simp)
    (fun _ _ _ left _ h => left (List.append_eq_nil_iff.mp h).1)
    parsed

end OpenTuring.RegisterMachine.ProgramTree
