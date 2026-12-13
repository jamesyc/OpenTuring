/-
Copyright (c) 2026 James Chang

Use of this source code is governed by an MIT-style license that can be
found in the LICENSE file at the root of this repository.

SPDX-License-Identifier: MIT
-/
module
public import OpenTuring.Search.CounterExpressions
public import OpenTuring.Encoding.Pairing.ModelDecode

/-! Compile the shared counter expressions to first-order arithmetic
graphs. The output is the first slot, followed by a caller-selected number of inputs. -/
@[expose] public section
namespace OpenTuring.Search.CounterExpressions

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open OpenTuring.Internal

variable {inputs : Nat}

def tagDef (radix tag : Nat) : 𝚺ᴬ₁.Semisentence 3 :=
  .mkSigma “out a b. ∃ p, !cantorDef p b a ∧ out = ↑(radix) * p + ↑(tag)”

def CounterExpr.graph : CounterExpr inputs → 𝚺ᴬ₁.Semisentence (inputs + 1)
  | .input i => .mkSigma “out. out = !!#i.succ”
  | .number n => .mkSigma “out. out = ↑(n)”
  | .add left right =>
    let a := left.graph
    let b := right.graph
    .mkSigma “out. ∃ x y, !a x ⋯ ∧ !b y ⋯ ∧ out = x + y”
  | .pair left right =>
    let a := left.graph
    let b := right.graph
    .mkSigma “out. ∃ x y, !a x ⋯ ∧ !b y ⋯ ∧ !cantorDef out x y”
  | .first operand =>
    let a := operand.graph
    .mkSigma “out. ∃ x, !a x ⋯ ∧ !cantorLeftDef out x”
  | .second operand =>
    let a := operand.graph
    .mkSigma “out. ∃ x, !a x ⋯ ∧ !cantorRightDef out x”
  | .scaled factor operand =>
    let a := operand.graph
    .mkSigma “out. ∃ x, !a x ⋯ ∧ out = ↑(factor) * x”
  | .tagged radix tag left right =>
    let a := left.graph
    let b := right.graph
    .mkSigma “out. ∃ x y, !a x ⋯ ∧ !b y ⋯ ∧ !(tagDef radix tag) out x y”
  | .ifEqual left right yes no =>
    let a := left.graph
    let b := right.graph
    let y := yes.graph
    let n := no.graph
    .mkSigma “out. ∃ p q, !a p ⋯ ∧ !b q ⋯ ∧ ((p = q ∧ !y out ⋯) ∨ (p ≠ q ∧ !n out ⋯))”

variable {V : Type u} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

noncomputable def modelTag (radix tag : Nat) (a b : V) : V :=
  (radix : V) * cantor b a + (tag : V)

theorem tagDef_eval (radix tag : Nat) (out a b : V) :
    (tagDef radix tag).val.Evalb ![out, a, b] ↔ out = modelTag radix tag a b := by
  simp [tagDef, modelTag, cantor_defined.iff, numeral_eq_natCast]

noncomputable def CounterExpr.modelEval (s : Fin inputs → V) : CounterExpr inputs → V
  | .input r => s r
  | .number n => (n : V)
  | .add a b => a.modelEval s + b.modelEval s
  | .pair a b => cantor (a.modelEval s) (b.modelEval s)
  | .first p => cantorLeft (p.modelEval s)
  | .second p => cantorRight (p.modelEval s)
  | .scaled factor a => (factor : V) * a.modelEval s
  | .tagged radix tag a b => modelTag radix tag (a.modelEval s) (b.modelEval s)
  | .ifEqual a b yes no => if a.modelEval s = b.modelEval s then yes.modelEval s else no.modelEval s

theorem CounterExpr.graph_eval (expr : CounterExpr inputs) (v : Fin (inputs + 1) → V) :
    expr.graph.val.Evalb v ↔ v 0 = expr.modelEval (v ·.succ) := by
  induction expr generalizing v with
  | input i => simp [graph, modelEval]
  | number n => simp [graph, modelEval, numeral_eq_natCast]
  | add a b ha hb => simp [graph, modelEval, ha, hb, BinderNotation.finSuccItr]
  | pair a b ha hb => simp [graph, modelEval, ha, hb, cantor_defined.iff, BinderNotation.finSuccItr]
  | first a ih => simp [graph, modelEval, ih, cantorLeft_eval, BinderNotation.finSuccItr]
  | second a ih => simp [graph, modelEval, ih, cantorRight_eval, BinderNotation.finSuccItr]
  | scaled factor a ih => simp [graph, modelEval, ih, BinderNotation.finSuccItr, numeral_eq_natCast]
  | tagged radix tag a b ha hb =>
    simp [graph, modelEval, ha, hb, tagDef_eval, BinderNotation.finSuccItr]
  | ifEqual a b yes no ha hb hy hn =>
    by_cases equal : a.modelEval (v ·.succ) = b.modelEval (v ·.succ) <;>
      simp [graph, modelEval, ha, hb, hy, hn, BinderNotation.finSuccItr, equal]

theorem CounterExpr.eval_closed (e : CounterExpr inputs) (closed : e.closed = true)
    (s : Fin inputs → V) : e.modelEval s = (e.eval (fun _ => 0) : V) := by
  induction e with
  | input i => simp [CounterExpr.closed] at closed
  | number n => rfl
  | add a b left right | pair a b left right | tagged _ _ a b left right =>
    obtain ⟨aClosed, bClosed⟩ := Bool.and_eq_true_iff.mp closed
    simp [modelEval, modelTag, eval, taggedNat, left aClosed, right bClosed,
      Nat.cast_add, Nat.cast_mul, cantor_cast]
  | first a ih => simpa [modelEval, eval, ih closed] using cantorLeft_cast (V := V) (a.eval (fun _ => 0))
  | second a ih => simpa [modelEval, eval, ih closed] using cantorRight_cast (V := V) (a.eval (fun _ => 0))
  | scaled factor a ih => simp [modelEval, eval, ih closed, Nat.cast_mul]
  | ifEqual a b yes no ha hb hy hn =>
    obtain ⟨⟨⟨ca, cb⟩, cy⟩, cn⟩ := by simpa only [CounterExpr.closed, Bool.and_eq_true_iff] using closed
    simp only [modelEval, eval, ha ca, hb cb, hy cy, hn cn, nat_cast_inj]
    split <;> rfl

theorem CounterExpr.graph_defines (expr : CounterExpr inputs) :
    𝚺ᴬ₁.DefinedFunction (V := V) (fun input : Fin inputs → V => expr.modelEval input) expr.graph :=
  .mk (expr.graph_eval)

/-- Use a smaller arity by specifying which input supplies each slot. -/
def CounterExpr.graphOn {n : Nat} (expr : CounterExpr inputs) (slots : Fin (inputs + 1) → Fin n) :
    𝚺ᴬ₁.Semisentence n :=
  expr.graph.rew (Rew.subst (fun i => #(slots i)))

theorem CounterExpr.graphOn_eval {n : Nat} (expr : CounterExpr inputs) (slots : Fin (inputs + 1) → Fin n) (v : Fin n → V) :
    (expr.graphOn slots).val.Evalb v ↔ v (slots 0) = expr.modelEval (fun i => v (slots i.succ)) := by
  simpa only [graphOn, Bounding.HierarchySymbol.Semiformula.val_rew, Semiformula.eval_substs,
    Semiterm.val_bvar, Function.comp_def] using expr.graph_eval (fun i => v (slots i))

theorem arithmeticCompare_defined {k : Nat} (left right yes no : (Fin k → V) → V)
    (hl : 𝚺ᴬ₁.DefinableFunction (V := V) left)
    (hr : 𝚺ᴬ₁.DefinableFunction (V := V) right)
    (hy : 𝚺ᴬ₁.DefinableFunction (V := V) yes)
    (hn : 𝚺ᴬ₁.DefinableFunction (V := V) no) :
    𝚺ᴬ₁.DefinableFunction (V := V) (fun v => if left v = right v then yes v else no v) := by
  obtain ⟨l, leftGraph⟩ := hl
  obtain ⟨r, rightGraph⟩ := hr
  obtain ⟨y, yesGraph⟩ := hy
  obtain ⟨n, noGraph⟩ := hn
  let formula : 𝚺ᴬ₁.Semiformula V (k + 1) := .mkSigma
    “out. ∃ a b, !(l.val) a ⋯ ∧ !(r.val) b ⋯ ∧ ((a = b ∧ !(y.val) out ⋯) ∨ (a ≠ b ∧ !(n.val) out ⋯))”
  refine ⟨formula, fun v => ?_⟩
  have evaluation :
      formula.val.Eval v id ↔ ∃ a b : V, a = left (v ·.succ) ∧ b = right (v ·.succ) ∧
        ((a = b ∧ v 0 = yes (v ·.succ)) ∨ (a ≠ b ∧ v 0 = no (v ·.succ))) := by
    simp [formula, leftGraph.iff, rightGraph.iff, yesGraph.iff, noGraph.iff,
      BinderNotation.finSuccItr]
  rw [evaluation]
  by_cases eq : left (v ·.succ) = right (v ·.succ) <;> simp [eq]

theorem counterExpr_modelEval_defined {k : Nat} (expr : CounterExpr inputs) (s : (Fin k → V) → Fin inputs → V)
    (defined : ∀ r : Fin inputs, 𝚺ᴬ₁.DefinableFunction (V := V) (fun v => s v r)) :
    𝚺ᴬ₁.DefinableFunction (V := V) (fun v => expr.modelEval (s v)) := by
  have graph : 𝚺ᴬ₁.DefinableFunction (V := V) (fun input : Fin inputs → V => expr.modelEval input) :=
    expr.graph_defines.to_definable
  exact Bounding.HierarchySymbol.DefinableFunction.substitution (f := fun i v => s v i) graph defined

end OpenTuring.Search.CounterExpressions
