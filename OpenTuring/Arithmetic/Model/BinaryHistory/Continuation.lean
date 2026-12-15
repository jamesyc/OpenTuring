module

public import OpenTuring.Arithmetic.Model.BinaryHistory.Progress

/-! Two-sided continuation across any internally coded binary-machine run. -/

@[expose] public section
namespace OpenTuring.Arithmetic.Model.BinaryHistory

open _root_.FirstOrder _root_.FirstOrder.Language
open OpenTuring.Machine.Binary.Terminal

theorem arithHaltsFrom_iff_of_reach {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA)
    {N : Nat} {M : TM N} {first last : A} (ran : ArithReach A M first last) :
    ArithHaltsFrom A M first ↔ ArithHaltsFrom A M last := by
  refine ⟨?_, arithHaltsFrom_of_reach hPA ran⟩
  intro halted
  by_cases final : cFstA A last = zeroA A
  · exact ⟨last, arithReach_refl hPA M last, final⟩
  · exact arithHaltsFrom_of_reach_bwd hPA ran final halted

end OpenTuring.Arithmetic.Model.BinaryHistory
