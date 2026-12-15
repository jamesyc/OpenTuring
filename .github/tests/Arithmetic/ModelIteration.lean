module
import OpenTuring.Arithmetic.Model.Iteration.FixedPoint
import OpenTuring.Arithmetic.Model.PowerTwo

set_option warningAsError true
assert_not_imported Foundation.FirstOrder.Arithmetic.Basic OpenTuring.Theory.NF.Axioms
  OpenTuring.Theory.ZF.Axioms OpenTuring.RegisterMachine.Basic

open _root_.FirstOrder _root_.FirstOrder.Language
open OpenTuring.Arithmetic.Model OpenTuring.FirstOrder

example {A : Type} [L_arith.Structure A] (model : A ⊨ PA) (length start : A) :
    ∃ finish, Iteration.Iterates (succA A) length start finish :=
  Iteration.total model definable_succ length start

example {A : Type} [L_arith.Structure A] (model : A ⊨ PA)
    (f : A → A) (length start left right : A)
    (first : Iteration.Iterates f length start left)
    (last : Iteration.Iterates f length start right) : left = right :=
  Iteration.unique model first last

example {A : Type} [L_arith.Structure A] (model : A ⊨ PA)
    (f : A → A) (defined : DefinableFun1 A f)
    (firstLength lastLength start left right : A)
    (before : Iteration.Iterates f firstLength start left)
    (after : Iteration.Iterates f lastLength start right)
    (fixedLeft : f left = left) (fixedRight : f right = right) : left = right :=
  Iteration.fixed_unique model defined before after fixedLeft fixedRight

-- A given trace can be shortened even if its step function is not definable.
-- Totality for arbitrary starting states and lengths would require more.
example {A : Type u} [L_arith.Structure A] (model : A ⊨ PA)
    (f : A → A) (length start finish : A)
    (ran : Iteration.Iterates f (succA A length) start finish) :
    Iteration.Iterates f length (f start) finish := by
  obtain ⟨a, b, trace⟩ := ran
  obtain ⟨mid, c, d, edge, tail⟩ := OpenTuring.Arithmetic.BetaTraces.uncons model trace
  exact ⟨c, d, edge ▸ tail⟩

-- Both entry points retain uniform definability with model-valued lengths.
example {A : Type*} [L_arith.Structure A] (model : A ⊨ PA)
    (f : A → A) (defined : DefinableFun1 A f) (start : A) :
    Definable2 A (fun length finish => Iteration.Iterates f length start finish) :=
  Iteration.defined model defined (.proj 0) (.const start) (.proj 1)

example {A : Type*} [L_arith.Structure A] (model : A ⊨ PA)
    (f : A → A → A) (defined : DefinableFun2 A f) (start : A) :
    FiniteDefinable L_arith A
      (fun xs : Fin 3 → A => Iteration.Iterates (f (xs 0)) (xs 1) start (xs 2)) :=
  Iteration.defined_parameter model defined (.proj 0) (.proj 1) (.const start) (.proj 2)

-- The trace definition needs only the carrier structure, not PA.
example {A : Type} [L_arith.Structure A] (length finish : A) :
    pow2Spec A length finish ↔
      Iteration.Iterates (mulA A (ofNatA A 2)) length (ofNatA A 1) finish :=
  Iff.rfl

example {A : Type} [L_arith.Structure A] (model : A ⊨ PA) (length : A) :
    pow2A A (succA A length) = mulA A (ofNatA A 2) (pow2A A length) :=
  pa_pow2_succ model length
