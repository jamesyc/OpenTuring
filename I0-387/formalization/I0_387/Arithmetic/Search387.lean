module
public import I0_387.Arithmetic.Command387
public import I0_387.Arithmetic.Initial
public import I0_387.Arithmetic.SearchRuntime

@[expose] public section

/-! Instantiation by the actual 387 table, its finite checked control
relation, and the literal startup. -/
namespace I0_387Native.Program
open I0_387.SourceControl (sourceStep)
open I0_387Native.Physical OpenTuring.Internal OpenTuring.Arithmetic.Machine.Offset
open OpenTuring.ArithmeticSequence OpenTuring.Calculus.ProofCommands
open OpenTuring.Calculus.SevenHead.Books (Proves)
open OpenTuring.Search.ModelScheduler (pendingInput nextIndex)
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
attribute [local irreducible] Seen At sourceStep bank sourceNodes
  I0_387.Source.revised I0_387.Source.choice

noncomputable def seedStore (C : CalculusConfig) : ProofStore V :=
  ⟨(C.rankCode : V),cantor (C.choiceCode : V) 0,0,0⟩

theorem seed_valid (C : CalculusConfig) : ProofCommands.Carried C (seedStore C : ProofStore V) :=
  ⟨Proves.single .secondAxiom,ProofCommands.StoredStack.empty.push (Proves.single .firstAxiom),Proves.single .truth⟩

omit [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] in
private theorem initialBase_eq (n : V) : initialBase n = stream n 0 := by
  funext i
  rcases i with _|⟨_|⟨_|⟨_|⟨_|⟨_|⟨_|⟨_|⟨_|i⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp [initialBase,stream]

theorem initial_command : AtCommand sourceNodes (7 : V) 0 (seedStore CalculusConfig.revised) := by
  have actual := initial_seen (V := V)
  rw [initialBase_eq,revised_choice_code,revised_rank_code] at actual
  change Seen sourceStep sourceNodes (0 : V) fresh (commandRegisters 7 0 (seedStore CalculusConfig.revised))
  rw [←bank_command]
  exact actual

theorem stops_iff : Stops (0 : V) ↔ (haltsDef I0_387.offsetMachine).val.Evalb (![] : Fin 0 → V) := by
  rw [haltsDef_eval]
  constructor
  · rintro ⟨n,terminal⟩
    exact ⟨n,by simpa only [trace_from_blank,Terminal] using terminal⟩
  · rintro ⟨n,terminal⟩
    exact ⟨n,by simpa only [trace_from_blank,Terminal] using terminal⟩

/-- Concrete command execution, internal induction, and the literal startup
supply all fields, without an assumption that model counters are standard. -/
noncomputable def searchRuntime : Search.Runtime (V := V) CalculusConfig.revised
    ((haltsDef I0_387.offsetMachine).val.Evalb (![] : Fin 0 → V)) where
  At := AtCommand sourceNodes
  at_defined := command_defined sourceNodes
  first := 7
  initial := seedStore CalculusConfig.revised
  initial_at := initial_command
  initial_valid := seed_valid _
  run_packet := by
    intro n q s here cmd tail packed
    have ran := here.run_packet source_closed cmd packed
    cases step : ProofCommands.execute CalculusConfig.revised cmd s with
    | none => exact stops_iff.mp (by simpa only [step,CommandOutcome] using ran)
    | some t => exact (by simpa only [step,CommandOutcome] using ran)
  bound := by
    intro halted
    obtain ⟨b,bounded⟩ := halted_trace_bound halted
    refine ⟨b,fun n q s here => ?_⟩
    exact here.register_bound bounded (by decide : 0 ∈ I0_387.Physical.logicalSlot)

end I0_387Native.Program
