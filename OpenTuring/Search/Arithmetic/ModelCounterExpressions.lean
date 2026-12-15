module

public import OpenTuring.Search.CounterExpressions
public import OpenTuring.Arithmetic.Model.PA.CantorDynamics
public import OpenTuring.FirstOrder.Definability.Conditionals

/-! Counter expressions in the Mathlib-language PA model interface.
The expression syntax is shared with native evaluation and the separate
Foundation-language arithmetic compilation component.
-/

@[expose] public section
namespace OpenTuring.Search.CounterExpressions

open _root_.FirstOrder _root_.FirstOrder.Language
open OpenTuring.FirstOrder OpenTuring.Arithmetic.Model

variable {inputs : Nat} {A : Type} [L_arith.Structure A]

open Classical in
noncomputable def CounterExpr.evalModel (env : Fin inputs → A) : CounterExpr inputs → A
  | .input r => env r
  | .number n => ofNatA A n
  | .add a b => addA A (a.evalModel env) (b.evalModel env)
  | .pair a b => pairC A (a.evalModel env) (b.evalModel env)
  | .first p => fstC A (p.evalModel env)
  | .second p => sndC A (p.evalModel env)
  | .scaled factor a => mulA A (ofNatA A factor) (a.evalModel env)
  | .tagged radix tag a b => addA A
      (mulA A (ofNatA A radix) (pairC A (b.evalModel env) (a.evalModel env))) (ofNatA A tag)
  | .ifEqual a b yes no =>
      if a.evalModel env = b.evalModel env then yes.evalModel env else no.evalModel env

theorem CounterExpr.evalModel_defined (model : A ⊨ PA) (expr : CounterExpr inputs)
    {n : Nat} (env : (Fin n → A) → Fin inputs → A)
    (defined : ∀ r, FiniteDefinableFunction L_arith A (fun xs => env xs r)) :
    FiniteDefinableFunction L_arith A (fun xs => expr.evalModel (env xs)) := by
  classical
  induction expr with
  | input r => exact defined r
  | number n => exact .const _
  | add a b ha hb => exact definable_add.app₂ ha hb
  | pair a b ha hb => exact (pa_definableFun2_pairC model).app₂ ha hb
  | first p hp => exact (pa_definableFun1_fstC model).comp hp
  | second p hp => exact (pa_definableFun1_sndC model).comp hp
  | scaled factor a ha => exact definable_mul.app₂ (.const _) ha
  | tagged radix tag a b ha hb =>
      exact definable_add.app₂
        (definable_mul.app₂ (.const _) ((pa_definableFun2_pairC model).app₂ hb ha)) (.const _)
  | ifEqual a b yes no ha hb hy hn => exact .conditional (ha.eq hb) hy hn

end OpenTuring.Search.CounterExpressions
