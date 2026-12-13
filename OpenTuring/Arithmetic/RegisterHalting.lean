module
public import OpenTuring.RegisterMachine.ModelTransfer

/-! Halting from a family of initial states at a fixed instruction.
The registers may depend on an arbitrary finite tuple of parameters. -/
@[expose] public section
namespace OpenTuring.Arithmetic.RegisterDefinability
open OpenTuring.FirstOrder
open _root_.FirstOrder _root_.FirstOrder.Language
open OpenTuring.Arithmetic.Model OpenTuring.RegisterMachine.ModelTransfer

theorem halts {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA) {n r l : Nat}
    (prog : OpenTuring.RegisterMachine.Program (Fin r) (Fin l)) (pc : Fin l)
    (regs : (Fin n → A) → Fin r → A)
    (defined : ∀ i, FiniteDefinableFunction L_arith A (fun xs => regs xs i)) :
    FiniteDefinable L_arith A (fun xs => ArithRMHalts A prog ⟨pc,regs xs⟩) := by
  have code := (pa_definableFun2_cPair hPA).app₂ (.const (ofNatA A pc.val))
    (pack hPA (regs := regs) defined)
  refine FiniteDefinable.equiv ?_ ((pa_definable1_arithRMHaltsCode hPA prog).comp code)
  intro xs
  constructor
  · exact fun h => ⟨⟨pc,regs xs⟩,rfl,h⟩
  · rintro ⟨s,he,stop⟩
    change encodeRMStateA A ⟨pc,regs xs⟩ = encodeRMStateA _ s at he
    rw [pa_encodeRMState_inj hPA he]
    exact stop

end OpenTuring.Arithmetic.RegisterDefinability
