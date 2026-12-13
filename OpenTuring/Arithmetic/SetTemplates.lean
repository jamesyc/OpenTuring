module
public import OpenTuring.Logic.ExpandedTemplates
public import OpenTuring.Logic.SetScope
public import Mathlib.Data.Fin.VecNotation

open OpenTuring.Logic.Membership
@[expose] public section

namespace OpenTuring.Logic.FirstOrder.Expanded

universe u v
variable {Name : Type u} {V : Type v} {E G : V → V → Prop}

def numeralAt (n : Nat) (a : Argument Name) : Formula Name :=
  instantiateTemplate ⟨UncheckedSetFormula.numeral n 0 1,
    UncheckedSetFormula.scope_numeral n (Nat.zero_lt_succ 0)⟩ ![a]

theorem numeralAt_scope {n k : Nat} {a : Argument Name} (ha : a.bound k) : Bound (numeralAt n a) k := by
  apply instantiateTemplate_scope
  exact Fin.cases ha (fun i => i.elim0)

theorem numeralAt_eval (names : Name → V) (n : Nat) (a : Argument Name) (env : Nat → V) :
    eval E G names (numeralAt n a) env ↔ OpenTuring.SetTheory.Arithmetic.Numeral E n (a.value names env) := by
  have bridge := (instantiateTemplate_eval (E := E) (G := G) _ ![a] names env).trans
    (UncheckedSetFormula.eval_scoped (UncheckedSetFormula.numeral n 0)
      (UncheckedSetFormula.scope_numeral n (Nat.zero_lt_succ 0))
      (fun i => (![a] i).value names env) (env 0))
  exact bridge.trans (by simpa (disch := decide) [ScopedFormula.extendEnv] using
    (UncheckedSetFormula.holds_numeral (E := E) (env := ScopedFormula.extendEnv (fun i => (![a] i).value names env) (env 0)) n (Nat.zero_lt_succ 0)))

def additionAt (a b c : Argument Name) : Formula Name :=
  instantiateTemplate ⟨UncheckedSetFormula.addition 0 1 2 3,
    UncheckedSetFormula.scope_addition (by decide) (by decide) (by decide)⟩ ![a, b, c]

theorem additionAt_scope {n : Nat} {a b c : Argument Name}
    (ha : a.bound n) (hb : b.bound n) (hc : c.bound n) : Bound (additionAt a b c) n := by
  apply instantiateTemplate_scope
  exact Fin.cases ha (Fin.cases hb (Fin.cases hc (fun i => i.elim0)))

theorem additionAt_eval (names : Name → V) (a b c : Argument Name) (env : Nat → V) :
    eval E G names (additionAt a b c) env ↔
      OpenTuring.SetTheory.Arithmetic.Add E (a.value names env) (b.value names env) (c.value names env) := by
  have bridge := (instantiateTemplate_eval (E := E) (G := G) _ ![a, b, c] names env).trans
    (UncheckedSetFormula.eval_scoped (UncheckedSetFormula.addition 0 1 2)
      (UncheckedSetFormula.scope_addition (by decide) (by decide) (by decide))
      (fun i => (![a, b, c] i).value names env) (env 0))
  exact bridge.trans (by simpa (disch := decide) [ScopedFormula.extendEnv] using
    (UncheckedSetFormula.holds_addition (E := E) (d := 3) (a := 0) (b := 1) (c := 2) (env := ScopedFormula.extendEnv (fun i => (![a, b, c] i).value names env) (env 0)) (by decide) (by decide) (by decide)))

def multiplicationAt (a b c : Argument Name) : Formula Name :=
  instantiateTemplate ⟨UncheckedSetFormula.multiplication 0 1 2 3,
    UncheckedSetFormula.scope_multiplication (by decide) (by decide) (by decide)⟩ ![a, b, c]

theorem multiplicationAt_scope {n : Nat} {a b c : Argument Name}
    (ha : a.bound n) (hb : b.bound n) (hc : c.bound n) : Bound (multiplicationAt a b c) n := by
  apply instantiateTemplate_scope
  exact Fin.cases ha (Fin.cases hb (Fin.cases hc (fun i => i.elim0)))

theorem multiplicationAt_eval (names : Name → V) (a b c : Argument Name) (env : Nat → V) :
    eval E G names (multiplicationAt a b c) env ↔
      OpenTuring.SetTheory.Arithmetic.Mul E (a.value names env) (b.value names env) (c.value names env) := by
  have bridge := (instantiateTemplate_eval (E := E) (G := G) _ ![a, b, c] names env).trans
    (UncheckedSetFormula.eval_scoped (UncheckedSetFormula.multiplication 0 1 2)
      (UncheckedSetFormula.scope_multiplication (by decide) (by decide) (by decide))
      (fun i => (![a, b, c] i).value names env) (env 0))
  exact bridge.trans (by simpa (disch := decide) [ScopedFormula.extendEnv] using
    (UncheckedSetFormula.holds_multiplication (E := E) (d := 3) (a := 0) (b := 1) (c := 2) (env := ScopedFormula.extendEnv (fun i => (![a, b, c] i).value names env) (env 0)) (by decide) (by decide) (by decide)))

end OpenTuring.Logic.FirstOrder.Expanded
