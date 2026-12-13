module
public import OpenTuring.Calculus.CGB2.Primitive
open OpenTuring.Encoding.Pairing

@[expose] public section

namespace OpenTuring.Calculus.CGB2.Emitter

open OpenTuring.Calculus.CGB2.Primitive

/-- Small symbolic arithmetic syntax. Pairing is never expanded into an
enormous decimal formula code. The evaluation theorems justify every rewrite. -/
inductive Expr where
  | lit : Nat → Expr
  | input : Nat → Expr
  | pair : Expr → Expr → Expr
  | first : Expr → Expr
  | second : Expr → Expr
  | scaled : Expr → Expr
  | add : Expr → Nat → Expr
  deriving DecidableEq, Repr

def Expr.eval (ρ : Nat → Nat) : Expr → Nat
  | .lit n => n
  | .input i => ρ i
  | .pair a b => Cantor.pair (a.eval ρ) (b.eval ρ)
  | .first a => Cantor.unpairLeft (a.eval ρ)
  | .second a => Cantor.unpairRight (a.eval ρ)
  | .scaled a => 4 * a.eval ρ
  | .add a n => a.eval ρ + n

def pairExpr : Expr → Expr → Expr
  | .lit 0, .lit 0 => .lit 0
  | a, b => .pair a b

def firstExpr : Expr → Expr
  | .pair a _ => a
  | .lit 0 => .lit 0
  | a => .first a

def secondExpr : Expr → Expr
  | .pair _ b => b
  | .lit 0 => .lit 0
  | a => .second a

def addExpr (a : Expr) (n : Nat) : Expr :=
  match a with
  | .lit m => .lit (m + n)
  | .add x m => .add x (m + n)
  | _ => if n = 0 then a else .add a n

def tagExpr (tag : Nat) (a b : Expr) : Expr :=
  addExpr (.scaled (pairExpr a b)) tag

@[simp] theorem eval_pairExpr (ρ : Nat → Nat) (a b : Expr) :
    (pairExpr a b).eval ρ = Cantor.pair (a.eval ρ) (b.eval ρ) := by
  cases a <;> cases b <;> simp [pairExpr, Expr.eval]
  split <;> simp_all [Expr.eval, Cantor.pair, OpenTuring.Encoding.Pairing.Cantor.pair]

@[simp] theorem eval_firstExpr (ρ : Nat → Nat) (a : Expr) :
    (firstExpr a).eval ρ = Cantor.unpairLeft (a.eval ρ) := by
  cases a <;> simp [firstExpr, Expr.eval]
  split <;> simp_all [Expr.eval, Cantor.unpairLeft,
    OpenTuring.Encoding.Pairing.Cantor.unpair, OpenTuring.Encoding.Pairing.Cantor.locate]

@[simp] theorem eval_secondExpr (ρ : Nat → Nat) (a : Expr) :
    (secondExpr a).eval ρ = Cantor.unpairRight (a.eval ρ) := by
  cases a <;> simp [secondExpr, Expr.eval]
  split <;> simp_all [Expr.eval, Cantor.unpairRight,
    OpenTuring.Encoding.Pairing.Cantor.unpair, OpenTuring.Encoding.Pairing.Cantor.locate]

@[simp] theorem eval_addExpr (ρ : Nat → Nat) (a : Expr) (n : Nat) :
    (addExpr a n).eval ρ = a.eval ρ + n := by
  cases a <;> simp [addExpr, Expr.eval, Nat.add_assoc]
  all_goals split <;> simp_all [Expr.eval]

@[simp] theorem eval_tagExpr (ρ : Nat → Nat) (tag : Nat) (a b : Expr) :
    (tagExpr tag a b).eval ρ = 4 * Cantor.pair (a.eval ρ) (b.eval ρ) + tag := by
  simp [tagExpr, Expr.eval]

def Formula.expr : Formula → Expr
  | .F => .lit 2
  | .I a b => tagExpr 4 (Formula.expr b) (Formula.expr a)
  | .Q x a => tagExpr 5 (.lit x) (Formula.expr a)
  | .N x y => tagExpr 6 (.lit x) (.lit y)
  | .E x y => tagExpr 7 (.lit x) (.lit y)

@[simp] theorem Formula.eval_expr (ρ : Nat → Nat) (f : Formula) :
    (Formula.expr f).eval ρ = f.code := by
  induction f <;> simp_all [Formula.expr, Formula.code, Expr.eval, cF, cI, cQ, cM, cE]

inductive Op where
  | push | imp | inc
  deriving DecidableEq, Repr

/-- Two affected registers. All other registers are frame parameters at this
abstract macro interface; a physical macro simulation is a separate obligation. -/
structure Registers (α : Type) where
  top : α
  stack : α
  deriving DecidableEq, Repr

def executeOp : Op → Registers Nat → Registers Nat
  | .push, r => ⟨0, Cantor.pair r.top r.stack⟩
  | .imp, r => ⟨cI (Cantor.unpairLeft r.stack) r.top, Cantor.unpairRight r.stack⟩
  | .inc, r => ⟨r.top + 1, r.stack⟩

def symbolicOp : Op → Registers Expr → Registers Expr
  | .push, r => ⟨.lit 0, pairExpr r.top r.stack⟩
  | .imp, r => ⟨tagExpr 4 r.top (firstExpr r.stack), secondExpr r.stack⟩
  | .inc, r => ⟨addExpr r.top 1, r.stack⟩

def Registers.evaluate (ρ : Nat → Nat) (r : Registers Expr) : Registers Nat :=
  ⟨r.top.eval ρ, r.stack.eval ρ⟩

theorem symbolicOp_sound (ρ : Nat → Nat) (op : Op) (r : Registers Expr) :
    (symbolicOp op r).evaluate ρ = executeOp op (r.evaluate ρ) := by
  cases op <;> simp [symbolicOp, executeOp, Registers.evaluate, Expr.eval, cI]

def execute (ops : List Op) (r : Registers Nat) : Registers Nat :=
  ops.foldl (fun s op => executeOp op s) r

def symbolic (ops : List Op) (r : Registers Expr) : Registers Expr :=
  ops.foldl (fun s op => symbolicOp op s) r

theorem symbolic_sound (ρ : Nat → Nat) (ops : List Op) (r : Registers Expr) :
    (symbolic ops r).evaluate ρ = execute ops (r.evaluate ρ) := by
  induction ops generalizing r with
  | nil => rfl
  | cons op rest ih =>
    simp only [symbolic, execute, List.foldl_cons] at *
    rw [ih, symbolicOp_sound]

end OpenTuring.Calculus.CGB2.Emitter
