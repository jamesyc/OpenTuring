module
public import Std

/-! Partial postfix evaluation, independent of any arithmetic or machine.
Underflow is an explicit failure. Evaluation commutes with homomorphisms of
the value operations, allowing a symbolic expression check to certify all
numeric substitutions at once.
-/
@[expose] public section

namespace OpenTuring.Encoding.Postfix

universe u v w u'

inductive Token (Value : Type u) (Unary : Type v) (Binary : Type w) where
  | value (x : Value)
  | unary (op : Unary)
  | binary (op : Binary)
  deriving DecidableEq, Repr

variable {Value : Type u} {Unary : Type v} {Binary : Type w}
variable {Value' : Type u'}

def Token.map (f : Value → Value') : Token Value Unary Binary → Token Value' Unary Binary
  | .value x => .value (f x)
  | .unary op => .unary op
  | .binary op => .binary op

def step (unary : Unary → Value → Value) (binary : Binary → Value → Value → Value) :
    Token Value Unary Binary → List Value → Option (List Value)
  | .value x, stack => some (x :: stack)
  | .unary op, x :: stack => some (unary op x :: stack)
  | .binary op, y :: x :: stack => some (binary op x y :: stack)
  | _, _ => none

def run (unary : Unary → Value → Value) (binary : Binary → Value → Value → Value) :
    List (Token Value Unary Binary) → List Value → Option (List Value)
  | [], stack => some stack
  | op :: ops, stack => (step unary binary op stack).bind (run unary binary ops)

theorem run_append (unary : Unary → Value → Value)
    (binary : Binary → Value → Value → Value)
    (xs ys : List (Token Value Unary Binary)) (stack : List Value) :
    run unary binary (xs ++ ys) stack =
      (run unary binary xs stack).bind (run unary binary ys) := by
  induction xs generalizing stack with
  | nil => rfl
  | cons op ops ih =>
    simp only [List.cons_append, run]
    cases h : step unary binary op stack with
    | none => rfl
    | some next => exact ih next

theorem step_frame (unary : Unary → Value → Value)
    (binary : Binary → Value → Value → Value)
    (op : Token Value Unary Binary) {stack output : List Value}
    (h : step unary binary op stack = some output) (tail : List Value) :
    step unary binary op (stack ++ tail) = some (output ++ tail) := by
  cases op with
  | value x =>
    simp only [step, Option.some.injEq] at h
    subst output
    rfl
  | unary op =>
    cases stack with
    | nil => contradiction
    | cons x stack =>
      simp only [step, Option.some.injEq] at h
      subst output
      rfl
  | binary op =>
    cases stack with
    | nil => contradiction
    | cons y stack =>
      cases stack with
      | nil => contradiction
      | cons x stack =>
        simp only [step, Option.some.injEq] at h
        subst output
        rfl

/-- Successful evaluation never inspects an additional stack suffix. -/
theorem run_frame (unary : Unary → Value → Value)
    (binary : Binary → Value → Value → Value)
    (ops : List (Token Value Unary Binary)) {stack output : List Value}
    (h : run unary binary ops stack = some output) (tail : List Value) :
    run unary binary ops (stack ++ tail) = some (output ++ tail) := by
  induction ops generalizing stack with
  | nil =>
    simp only [run, Option.some.injEq] at h
    subst output
    rfl
  | cons op ops ih =>
    cases hs : step unary binary op stack with
    | none => simp only [run, hs, Option.bind_none] at h; contradiction
    | some next =>
      simp only [run, hs, Option.bind_some] at h
      have hf := step_frame unary binary op hs tail
      simp only [run, hf, Option.bind_some]
      exact ih h

theorem step_map (f : Value → Value')
    (unary : Unary → Value → Value) (binary : Binary → Value → Value → Value)
    (unary' : Unary → Value' → Value') (binary' : Binary → Value' → Value' → Value')
    (map_unary : ∀ op x, f (unary op x) = unary' op (f x))
    (map_binary : ∀ op x y, f (binary op x y) = binary' op (f x) (f y))
    (op : Token Value Unary Binary) (stack : List Value) :
    step unary' binary' (op.map f) (stack.map f) =
      (step unary binary op stack).map (List.map f) := by
  cases op with
  | value x => rfl
  | unary op =>
    cases stack <;> simp only [Token.map, List.map_nil, List.map_cons, step,
      Option.map_none, Option.map_some, map_unary]
  | binary op =>
    cases stack with
    | nil => rfl
    | cons y stack =>
      cases stack <;> simp only [Token.map, List.map_nil, List.map_cons, step,
        Option.map_none, Option.map_some, map_binary]

theorem run_map (f : Value → Value')
    (unary : Unary → Value → Value) (binary : Binary → Value → Value → Value)
    (unary' : Unary → Value' → Value') (binary' : Binary → Value' → Value' → Value')
    (map_unary : ∀ op x, f (unary op x) = unary' op (f x))
    (map_binary : ∀ op x y, f (binary op x y) = binary' op (f x) (f y))
    (ops : List (Token Value Unary Binary)) (stack : List Value) :
    run unary' binary' (ops.map (Token.map f)) (stack.map f) =
      (run unary binary ops stack).map (List.map f) := by
  induction ops generalizing stack with
  | nil => rfl
  | cons op ops ih =>
    simp only [List.map_cons, run, step_map f unary binary unary' binary' map_unary map_binary]
    cases h : step unary binary op stack with
    | none => rfl
    | some next => exact ih next

end OpenTuring.Encoding.Postfix
