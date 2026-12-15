module
import OpenTuring.RegisterMachine.ModelMacros.Cantor

set_option warningAsError true
assert_not_imported Foundation.FirstOrder.Arithmetic.Basic OpenTuring.Theory.NF.Axioms
  OpenTuring.Theory.ZF.Axioms

open _root_.FirstOrder _root_.FirstOrder.Language
open OpenTuring OpenTuring.Arithmetic.Model OpenTuring.RegisterMachine
open OpenTuring.RegisterMachine.ModelMacros

namespace ModelMacroConsumer

private def program : Program (Fin 3) (Fin 7) := fun pc => match pc.val with
  | 0 => .inc 1 1
  | 1 => .decNZ 2 3 2
  | 2 => .inc 0 0
  | 3 => .decNZ 1 5 4
  | 4 => .inc 2 3
  | 5 => .decNZ 2 6 1
  | _ => .halt

private def site (i : Fin 6) : Fin 7 := ⟨i.val, by omega⟩

private def registers {A : Type} (output top work : A) : Fin 3 → A :=
  fun i => match i.val with | 0 => output | 1 => top | _ => work

private theorem cases_three (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  have cases : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
  rcases cases with h | h | h
  · exact .inl (Fin.ext h)
  · exact .inr (.inl (Fin.ext h))
  · exact .inr (.inr (Fin.ext h))

private theorem view {A : Type} [L_arith.Structure A] :
    ThreeView (registers (A := A)) 0 1 2 := by
  constructor
  · intros; rfl
  · intros; rfl
  · intros; rfl
  · intros; funext i; rcases cases_three i with h | h | h <;> subst i <;> rfl
  · intros; funext i; rcases cases_three i with h | h | h <;> subst i <;> rfl
  · intros; funext i; rcases cases_three i with h | h | h <;> subst i <;> rfl

private theorem code : Macros.PairCode program 0 1 2 site 6 := by decide +kernel

-- Both values range over the entire model; no numeral representation is assumed.
example {A : Type} [L_arith.Structure A] (model : A ⊨ PA) (left right : A) :
    ArithRMHalts A program ⟨0, registers (zeroA A) left right⟩ ↔
      ArithRMHalts A program ⟨6, registers (pairC A left right) (zeroA A) (zeroA A)⟩ :=
  (ModelMacros.pair model code registers view left right).halting

example {A : Type} [L_arith.Structure A] (model : A ⊨ PA) (left right : A) :
    ArithRMHalts A program ⟨0, registers (zeroA A) left right⟩ := by
  apply (ModelMacros.pair model code registers view left right).mpr
  exact ModelTransfer.arithRMHalts_refl model program _ rfl

end ModelMacroConsumer
