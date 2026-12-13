module
public import OpenTuring.RegisterMachine.ModelArithmetic
public import OpenTuring.RegisterMachine.Bypass

@[expose] public section

namespace OpenTuring.RegisterMachine.ArithmeticBypass
open OpenTuring.Arithmetic.Model
/-- A bypassed jump can leave a logical move pending at its physical predecessor.
A subsequent nonjump executes the predecessor's replacement instruction. -/
def Holds {A : Type} {R P : Nat} (source target : Program (Fin R) (Fin P))
    (physical : ArithRMState A R P → Prop) (s : ArithRMState A R P) : Prop :=
  physical s ∨ ∃ prev, source prev = .jmp s.pc ∧ target prev = source s.pc ∧
    (∀ other, source s.pc ≠ .jmp other) ∧ physical ⟨prev, s.regs⟩

theorem step {A : Type} [L_arith.Structure A] {R P : Nat}
    {source target : Program (Fin R) (Fin P)} (valid : Bypasses source target)
    {physical : ArithRMState A R P → Prop}
    (advance : ∀ {s t}, physical s → ArithRMStep A target s t → physical t)
    {s t : ArithRMState A R P} (held : Holds source target physical s)
    (edge : ArithRMStep A source s t) : Holds source target physical t := by
  rcases held with here | ⟨prev, jump, inline, terminal, here⟩
  · rcases valid s.pc with unchanged | ⟨dst, jump, inline, terminal⟩
    · exact Or.inl (advance here (by simpa only [ArithRMStep, unchanged] using edge))
    · have lands : t = ⟨dst, s.regs⟩ := by simpa only [ArithRMStep, jump] using edge
      subst t
      exact Or.inr ⟨s.pc, jump, inline, terminal, by cases s; exact here⟩
  · cases reads : source s.pc with
    | halt =>
      have same : t = s := by simpa only [ArithRMStep, reads] using edge
      subst t
      exact Or.inr ⟨prev, jump, inline, terminal, here⟩
    | jmp dst => exact (terminal dst reads).elim
    | inc r next =>
      exact Or.inl (advance here (by simpa only [ArithRMStep, inline, reads] using edge))
    | decNZ r z nz =>
      exact Or.inl (advance here (by simpa only [ArithRMStep, inline, reads] using edge))

theorem halted {A : Type} {R P : Nat}
    {source target : Program (Fin R) (Fin P)} (valid : Bypasses source target)
    {physical : ArithRMState A R P → Prop} {s : ArithRMState A R P}
    (held : Holds source target physical s) (stopped : source s.pc = .halt) :
    ∃ pc, target pc = .halt ∧ physical ⟨pc, s.regs⟩ := by
  rcases held with here | ⟨prev, _, inline, _, here⟩
  · rcases valid s.pc with unchanged | ⟨_, jump, _, _⟩
    · exact ⟨s.pc, unchanged.trans stopped, by cases s; exact here⟩
    · simp [stopped] at jump
  · exact ⟨prev, inline.trans stopped, here⟩

end OpenTuring.RegisterMachine.ArithmeticBypass
