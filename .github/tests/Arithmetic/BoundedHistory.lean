module
import OpenTuring.Arithmetic.Model.BinaryHistory.Bounded

set_option warningAsError true in
assert_not_imported OpenTuring.Theory.ZF.Axioms OpenTuring.SetTheory.BinaryPadding
  OpenTuring.RegisterMachine.Blocks.Cantor

open FirstOrder FirstOrder.Language
open OpenTuring.Arithmetic.Model OpenTuring.Arithmetic.Model.BinaryHistory
open OpenTuring.Machine.Binary.Terminal

example {A : Type} [L_arith.Structure A] (pa : A ⊨ PA)
    {n : Nat} [NeZero n] (M : TM n) (time : Nat) :
    (A ⊨ haltsWithin M time) ↔ ∃ i ≤ time, (M.steps i Config.init).state = none :=
  haltsWithin_iff pa M time

private def immediate : TM 1 := ⟨fun _ _ => .halt⟩

-- A missing row is visible at time zero, but the terminal move takes one tick.
example {A : Type} [L_arith.Structure A] (pa : A ⊨ PA) :
    ¬ (A ⊨ haltsWithin immediate 0) := by
  intro h
  obtain ⟨i,hi,stop⟩ := native_halts_of_haltsWithin pa h
  obtain rfl := Nat.eq_zero_of_le_zero hi
  cases stop

example {A : Type} [L_arith.Structure A] (pa : A ⊨ PA) :
    A ⊨ haltsWithin immediate 1 :=
  (haltsWithin_iff pa immediate 1).mpr ⟨1,le_rfl,rfl⟩
