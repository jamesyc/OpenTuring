module

public import OpenTuring.RegisterMachine.SupportValues
public import OpenTuring.RegisterMachine.ModelArithmetic

/-! The same finite support certificates remain valid in every PA model. -/

@[expose] public section
namespace OpenTuring.RegisterMachine

open _root_.FirstOrder _root_.FirstOrder.Language
open OpenTuring.FirstOrder OpenTuring.Arithmetic.Model

variable {A : Type} [L_arith.Structure A] {R P : Nat}

abbrev ArithSupported (mask : Fin R → Bool) (registers : Fin R → A) : Prop :=
  SupportedValue (zeroA A) mask registers

theorem arith_support_step (model : A ⊨ PA) (program : Program (Fin R) (Fin P))
    (mask : Fin P → Fin R → Bool) (checked : ∀ pc, (program pc).Supports mask pc)
    {s t : ArithRMState A R P} (supported : ArithSupported (mask s.pc) s.regs)
    (edge : ArithRMStep A program s t) : ArithSupported (mask t.pc) t.regs := by
  have valid := checked s.pc
  cases instruction : program s.pc with
  | halt =>
      simp only [ArithRMStep, instruction] at edge
      subst t
      exact supported
  | jmp target =>
      simp only [ArithRMStep, instruction] at edge
      subst t
      exact supported.mono (by simpa only [instruction, Instruction.Supports] using valid)
  | inc r target =>
      simp only [ArithRMStep, instruction] at edge
      subst t
      exact (supported.update_true r _).mono
        (by simpa only [instruction, Instruction.Supports] using valid)
  | decNZ r zero positive =>
      simp only [ArithRMStep, instruction] at edge
      simp only [instruction, Instruction.Supports] at valid
      rcases edge with ⟨value, rfl⟩ | ⟨value, successor, rfl⟩
      · exact (supported.remove_zero r value).mono valid.1
      · have allowed := supported.allowed_of_ne r (by
          rw [successor]
          exact (basicLaws_of_model model).succ_ne_zero value)
        exact (supported.update_allowed r value allowed).mono (valid.2 allowed)

theorem arithSupported_defined {n : Nat} (mask : Fin R → Bool)
    (registers : (Fin n → A) → Fin R → A)
    (defined : ∀ r, FiniteDefinableFunction L_arith A (fun xs => registers xs r)) :
    FiniteDefinable L_arith A (fun xs => ArithSupported mask (registers xs)) :=
  FiniteDefinable.all_fin (fun r => (FiniteDefinable.const (mask r = false)).imp
    ((defined r).eq (.const (zeroA A))))

end OpenTuring.RegisterMachine
