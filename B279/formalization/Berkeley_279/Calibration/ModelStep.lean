module
public import Berkeley_279.Calibration.ModelInstructions
public import Berkeley_279.Machine.GraphProgram
public import OpenTuring.Arithmetic.NativePA.Model
public import OpenTuring.ClassicalProof.Arithmetic.Internal.ModelBridge
public import OpenTuring.RegisterMachine.ModelArithmetic

@[expose] public section

namespace Berkeley_279.Native.Model
open OpenTuring.RegisterMachine OpenTuring.Arithmetic.Machine
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open OpenTuring.Arithmetic.Model
open OpenTuring.ClassicalProof.Arithmetic (PAM PAStructure)

section
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
local instance : PAStructure M := OpenTuring.Arithmetic.NativePA.arithmeticStructure M

/-- Raw registers of a coded arithmetic configuration are at the corresponding decoder site. -/
def ArithmeticAt (s : ArithRMState (PAM M) 9 Decoder.graph.size) : Prop :=
  AtSite s.pc (fun r => (s.regs r).raw)

theorem arithmeticAt_step
    (verified : ∀ i, i < Decoder.count →
      verifySite (Decoder.addr i) (Decoder.decode (Decoder.cmd i)) = true)
    {s t : ArithRMState (PAM M) 9 Decoder.graph.size}
    (held : ArithmeticAt s)
    (edge : ArithRMStep (PAM M) Decoder.finiteCommand s t) :
    ArithmeticAt t := by
  have works := decoder_instruction_works (M := M) verified s.pc
  cases read : Decoder.finiteCommand s.pc with
  | halt =>
    have same : t = s := by simpa only [ArithRMStep, read] using edge
    exact same.symm ▸ held
  | jmp dst =>
    simp only [read, InstructionWorks] at works
    simp only [ArithRMStep, read] at edge
    subst t
    exact works _ held
  | inc r dst =>
    simp only [read, InstructionWorks] at works
    simp only [ArithRMStep, read] at edge
    subst t
    have reached := works _ held
    unfold ArithmeticAt
    convert reached using 1
    funext i
    by_cases eq : i = r
    · subst i; simp [OpenTuring.Store.set]; rfl
    · simp [OpenTuring.Store.set, eq]
  | decNZ r z dst =>
    simp only [read, InstructionWorks] at works
    simp only [ArithRMStep, read] at edge
    rcases edge with ⟨empty, rfl⟩ | ⟨v, value, rfl⟩
    · exact (works _).1 (congrArg PAM.raw empty) held
    · have plus : (s.regs r).raw = v.raw + 1 := congrArg PAM.raw value
      have nonempty : (s.regs r).raw ≠ 0 := by rw [plus]; exact (zero_ne_add_one v.raw).symm
      have predecessor : (s.regs r).raw - 1 = v.raw := by rw [plus, add_sub_self]
      have reached := (works _).2 nonempty held
      unfold ArithmeticAt
      convert reached using 1
      funext i
      by_cases eq : i = r
      · subst i; simp [OpenTuring.Store.set, predecessor]
      · simp [OpenTuring.Store.set, eq]

theorem arithmeticAt_halt
    (verified : ∀ i, i < Decoder.count →
      verifySite (Decoder.addr i) (Decoder.decode (Decoder.cmd i)) = true)
    {s : ArithRMState (PAM M) 9 Decoder.graph.size}
    (held : ArithmeticAt s)
    (stop : Decoder.finiteCommand s.pc = .halt) :
    (haltsDef Berkeley_279.Machine.mirrorMachine).val.Evalb (![] : Fin 0 → M) := by
  have works := decoder_instruction_works (M := M) verified s.pc
  rw [stop] at works
  exact works _ held
end

end Berkeley_279.Native.Model
