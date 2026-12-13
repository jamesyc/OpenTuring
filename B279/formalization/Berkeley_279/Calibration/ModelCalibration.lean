module
public import Berkeley_279.Calibration.ModelInvariant
public import Berkeley_279.Calibration.ModelPhysical
public import Berkeley_279.Machine.DecoderCertified
public import Berkeley_279.Machine.NormalizedProgram
public import Berkeley_279.Search.ArithmeticSearch
@[expose] public section

namespace Berkeley_279.Native.Model
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open OpenTuring.ClassicalProof.Arithmetic OpenTuring.ClassicalProof.Arithmetic.Internal
open OpenTuring.RegisterMachine.ModelReachability
open OpenTuring.Arithmetic.Model
open OpenTuring.Arithmetic.NativePA OpenTuring.RegisterMachine.ArithmeticBypass
open OpenTuring.Arithmetic.Machine

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
local instance : PAStructure V := arithmeticStructure V
local instance : PAModel V := model

abbrev logicalProgramA := Decoder.logicalProgram

def logicalInitial : ArithRMState (PAM V) 9 Decoder.graph.size :=
  ⟨⟨21,by decide⟩,fun r => if r.val = 0 then ofNatA (PAM V) 2 else zeroA (PAM V)⟩

private theorem verified (i : Nat) (bound : i < Decoder.count) :
    verifySite (Decoder.addr i) (Decoder.decode (Decoder.cmd i)) = true :=
  (Decoder.every_site i bound).1

private theorem bypass : OpenTuring.RegisterMachine.Bypasses sourceProgram targetProgram :=
  Decoder.selective_bypass

theorem logicalInitial_reached : PendingAt (logicalState (logicalInitial (V := V))) := by
  apply Or.inl
  have values : (fun r : Fin 9 => ((logicalState (logicalInitial (V := V))).regs r).raw) =
      fun r => if r.val = 6 then (2 : V) else 0 := by
    funext r
    match r with
    | ⟨6, _⟩ => exact raw_ofNatA 2
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨7, _⟩ | ⟨8, _⟩ => rfl
  change At _ (registers _)
  rw [values]
  have same : registers (fun r : Fin 9 => if r.val = 6 then (2 : V) else 0) =
      fun r => if r = 6 then (2 : V) else 0 := by
    funext i
    by_cases bound : i < 9
    · simp [registers,bound]
    · have ne : i ≠ 6 := by omega
      simp [registers,bound,ne]
  rw [same]
  exact startup

theorem pending_step {s t : ArithRMState (PAM V) 9 Decoder.graph.size}
    (held : PendingAt (logicalState s)) (edge : ArithRMStep (PAM V) logicalProgramA s t) :
    PendingAt (logicalState t) := by
  have moved := permute_arithmetic_step Decoder.registerEquiv Decoder.logicalProgram edge
  rw [Decoder.rename_logical_program] at moved
  exact OpenTuring.RegisterMachine.ArithmeticBypass.step bypass
    (fun h e => arithmeticAt_step verified h e) held moved

theorem actual_halts_of_register_halting
    (halts : ArithRMHalts (PAM V) logicalProgramA logicalInitial) :
    (haltsDef Berkeley_279.Machine.machine).val.Evalb (![] : Fin 0 → V) := by
  obtain ⟨k,a,b,last,run,stop⟩ := halts
  have reached := reaches_preserves logicalProgramA (fun s => PendingAt (logicalState s))
    searchPredicate searchPredicate_definable searchPredicate_reads
    (fun _ _ h e => pending_step h e) run logicalInitial_reached
  have stopped : sourceProgram (logicalState last).pc = .halt := by
    change Decoder.physicalProgram last.pc = .halt
    rw [← Decoder.rename_logical_program]
    change (Decoder.logicalProgram last.pc).map Decoder.physicalRegister id = .halt
    change Decoder.logicalProgram last.pc = .halt at stop
    simp only [stop, OpenTuring.RegisterMachine.Instruction.map]
  obtain ⟨pc,terminal,physical⟩ := OpenTuring.RegisterMachine.ArithmeticBypass.halted bypass reached stopped
  exact Berkeley_279.Machine.Model.actual_halts_of_mirror_halts
    (arithmeticAt_halt verified physical terminal)

theorem actual_halts_of_proof_search
    (halts : OpenTuring.Calculus.CGB2.BeforeAX.Internal.Halts (Source.extraAxiomsA (A := PAM V))) :
    (haltsDef Berkeley_279.Machine.machine).val.Evalb (![] : Fin 0 → V) := by
  have run := Search.ArithmeticTree.arithRMHalts_of_halting (pam_models_PA (M := V)) halts
  have programs : Search.TreeData.registerProgram = logicalProgramA := by
    change Decoder.normalizedGraph.programWithFallback id (fun _ => .halt) = _
    exact Decoder.normalized_program_eq
  rw [programs] at run
  have initial :
      (⟨⟨21,by decide⟩,Search.ArithmeticTree.storeToRegsA (PAM V) (OpenTuring.Calculus.CGB2.initialState (arithmeticOperations (PAM V)))⟩ :
        ArithRMState (PAM V) 9 Decoder.graph.size) = logicalInitial := by
    congr 1
    funext r
    match r with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ | ⟨8, _⟩ => rfl
  apply actual_halts_of_register_halting
  convert run using 1
  exact iff_of_eq (congrArg (ArithRMHalts (PAM V) logicalProgramA) initial.symm)

end Berkeley_279.Native.Model
