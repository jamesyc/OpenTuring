module
public import Berkeley_279.Calibration.ModelFullDefinability
public import OpenTuring.RegisterMachine.ModelReachability
public import Berkeley_279.Calibration.ModelStep
public import Berkeley_279.Machine.GraphProgram
public import OpenTuring.Arithmetic.NativePA.Reachability
public import OpenTuring.RegisterMachine.ArithmeticBypass
@[expose] public section

namespace Berkeley_279.Native.Model
open OpenTuring.FirstOrder
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open OpenTuring.ClassicalProof.Arithmetic OpenTuring.ClassicalProof.Arithmetic.Internal
open OpenTuring.RegisterMachine.ModelReachability
open OpenTuring.Arithmetic.Model
open OpenTuring.Arithmetic.NativePA

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
local instance : PAStructure V := arithmeticStructure V
local instance : PAModel V := model

abbrev sourceProgram := Decoder.physicalProgram
abbrev targetProgram := Decoder.finiteCommand

def PhysicalAt (s : ArithRMState (PAM V) 9 Decoder.graph.size) : Prop :=
  AtSite s.pc (fun r => (s.regs r).raw)

def PendingAt (s : ArithRMState (PAM V) 9 Decoder.graph.size) : Prop :=
  OpenTuring.RegisterMachine.ArithmeticBypass.Holds sourceProgram targetProgram PhysicalAt s

abbrev logicalState (s : ArithRMState (PAM V) 9 Decoder.graph.size) :=
  permuteState Decoder.registerEquiv s

noncomputable def decodedRegisters (code : V) : Fin 9 → PAM V :=
  unpackFinA (PAM V) 9 (cSndA (PAM V) ⟨code⟩)

/-- A definable code-level form of the physical reach invariant. -/
def searchPredicate (code : V) : Prop :=
  ∀ pc : Fin Decoder.graph.size,
    cFstA (PAM V) ⟨code⟩ = ofNatA (PAM V) pc.val →
      PendingAt (logicalState ⟨pc,decodedRegisters code⟩)

theorem searchPredicate_reads (s : ArithRMState (PAM V) 9 Decoder.graph.size) :
    searchPredicate (encodeRMStateA (PAM V) s).raw ↔ PendingAt (logicalState s) := by
  have hPA := pam_models_PA (M := V)
  have regs : decodedRegisters (encodeRMStateA (PAM V) s).raw = s.regs := by
    simp only [decodedRegisters,encodeRMStateA,cSndA,pa_cUnpair_cPair hPA,pa_unpackFin_packFin hPA]
  have pc : cFstA (PAM V) ⟨(encodeRMStateA (PAM V) s).raw⟩ = ofNatA (PAM V) s.pc.val := by
    simp only [encodeRMStateA,cFstA,pa_cUnpair_cPair hPA]
  unfold searchPredicate
  rw [regs,pc]
  constructor
  · intro h
    exact h s.pc rfl
  · intro h q eq
    have same : s.pc = q := Fin.ext (pa_ofNat_inj hPA eq)
    subst q
    exact h

theorem searchPredicate_definable : ℒₒᵣ-predicate (searchPredicate (V := V)) := by
  have hPA := pam_models_PA (M := V)
  have frameDef (pc : Fin Decoder.graph.size) : ℒₒᵣ-predicate (fun code : V =>
      PhysicalAt (logicalState ⟨pc,decodedRegisters code⟩)) := by
    let fields (i : Nat) (v : Fin 1 → V) : V :=
      if bound : i < 9 then (decodedRegisters (v 0) (Decoder.logicalRegister ⟨i,bound⟩)).raw else 0
    have defined (i : Nat) : Language.DefinableFunction ℒₒᵣ (fields i) := by
      by_cases bound : i < 9
      · simpa only [fields,bound,↓reduceDIte,decodedRegisters] using
          function_raw ((unpack_definable (Decoder.logicalRegister ⟨i,bound⟩)).comp
            (f := fun code : PAM V => unpackFinA (PAM V) 9 code (Decoder.logicalRegister ⟨i,bound⟩))
            (pa_definableFun1_cSnd hPA))
      · simpa only [fields,bound,↓reduceDIte] using
          (Language.DefinableFunction.const (L := ℒₒᵣ) (k := 1) (0 : V))
    exact at_fully_definable (Decoder.addr pc.val) fields defined
  have pendingDef (pc : Fin Decoder.graph.size) : ℒₒᵣ-predicate (fun code : V =>
      PendingAt (logicalState ⟨pc,decodedRegisters code⟩)) := by
    apply (frameDef pc).or
    apply Language.Definable.fintype_exs
    intro prev
    change Language.Definable ℒₒᵣ (fun w : Fin 1 → V =>
      sourceProgram prev = .jmp pc ∧ targetProgram prev = sourceProgram pc ∧
      (∀ q, sourceProgram pc ≠ .jmp q) ∧ PhysicalAt (logicalState ⟨prev,decodedRegisters (w 0)⟩))
    exact (Language.Definable.const (sourceProgram prev = .jmp pc)).and
      ((Language.Definable.const (targetProgram prev = sourceProgram pc)).and
        ((Language.Definable.const (∀ q, sourceProgram pc ≠ .jmp q)).and (frameDef prev)))
  apply Language.Definable.fintype_all
  intro pc
  exact (definable_raw ((FiniteDefinableFunction.eq (pa_definableFun1_cFst hPA) (FiniteDefinableFunction.const (ofNatA (PAM V) pc.val))))).imp (pendingDef pc)

end Berkeley_279.Native.Model
