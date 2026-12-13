module

public import OpenTuring.Arithmetic.Model.BinaryHistory.Projection
public import ZF171.Bridge

/-! Convert the packed arithmetic configuration to the three numeric fields
used by the set-language halting sentence. -/

@[expose] public section

namespace ZF171.Internal
open _root_.FirstOrder _root_.FirstOrder.Language OpenTuring.Machine.Binary.Terminal OpenTuring.Arithmetic.Model OpenTuring.Arithmetic.Model.BinaryHistory
open ZF171.Verification

open OpenTuring.Arithmetic.Model.BinaryHistory.Projection

variable {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA)
include hPA

/-- An arbitrary PA model that satisfies the packed halting sentence has
a definable trace in the coordinates used by the membership-language formula. -/
theorem numeric_run_of_sigma1 (h : A ⊨ sigma1Halts candidate) :
    ∃ (k : A) (q l r : A → A),
      DefinableFun1 A q ∧ DefinableFun1 A l ∧ DefinableFun1 A r ∧
      q (zeroA A) = zeroA A ∧ l (zeroA A) = zeroA A ∧ r (zeroA A) = zeroA A ∧
      (∀ i : A, ltA A i k → NumericStep A candidate (q i) (l i) (r i)
        (q (succA A i)) (l (succA A i)) (r (succA A i))) ∧
      q k = ofNatA A 120 ∧ ∃ t : A, StackCons A false t (r k) := by
  obtain ⟨k,q,l,r,dq,dl,dr,hq,hl,hr,steps,i,b,t,missing,last,bit⟩ :=
    Projection.numeric_run_of_sigma1 hPA h
  rw [candidate_table] at missing
  obtain ⟨rfl,rfl⟩ := (halt_iff_control i b).mp (Option.map_eq_none_iff.mp missing)
  exact ⟨k,q,l,r,dq,dl,dr,hq,hl,hr,steps,last,t,bit⟩

end ZF171.Internal
