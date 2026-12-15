module

public import OpenTuring.Arithmetic.Model.PA.CantorDynamics
public import OpenTuring.Calculus.BinaryImplication

/-! The numerical binary-implication constructors in arbitrary PA models.
This component shares the native constructor's Cantor orientation and tags.
-/

@[expose] public section
namespace OpenTuring.Calculus.BinaryImplication.Model

open _root_.FirstOrder _root_.FirstOrder.Language
open OpenTuring.FirstOrder OpenTuring.Arithmetic.Model

variable {A : Type} [L_arith.Structure A]

noncomputable def atom (left right : A) : A :=
  addA A (pairC A right left) (pairC A right left)

noncomputable def imp (left right : A) : A := succA A (atom left right)

variable (hPA : A ⊨ PA)
include hPA

theorem atom_defined {n : Nat} {left right : (Fin n → A) → A}
    (hl : FiniteDefinableFunction L_arith A left)
    (hr : FiniteDefinableFunction L_arith A right) :
    FiniteDefinableFunction L_arith A (fun xs => atom (left xs) (right xs)) :=
  definable_add.app₂ ((pa_definableFun2_pairC hPA).app₂ hr hl)
    ((pa_definableFun2_pairC hPA).app₂ hr hl)

theorem imp_defined {n : Nat} {left right : (Fin n → A) → A}
    (hl : FiniteDefinableFunction L_arith A left)
    (hr : FiniteDefinableFunction L_arith A right) :
    FiniteDefinableFunction L_arith A (fun xs => imp (left xs) (right xs)) :=
  FiniteDefinableFunction.comp definable_succ (atom_defined hPA hl hr)

theorem atom_left_le (left right : A) : leA A left (atom left right) :=
  pa_le_trans hPA (pa_right_le_pairC hPA right left) (pa_le_add_self_right ..)

theorem atom_right_le (left right : A) : leA A right (atom left right) :=
  pa_le_trans hPA (pa_left_le_pairC hPA right left) (pa_le_add_self_right ..)

theorem imp_left_lt (left right : A) : ltA A left (imp left right) :=
  pa_lt_of_le_of_lt hPA (atom_left_le hPA left right)
    ((pa_lt_succ_iff_le hPA).mpr (pa_le_refl hPA _))

theorem imp_right_lt (left right : A) : ltA A right (imp left right) :=
  pa_lt_of_le_of_lt hPA (atom_right_le hPA left right)
    ((pa_lt_succ_iff_le hPA).mpr (pa_le_refl hPA _))

end OpenTuring.Calculus.BinaryImplication.Model
