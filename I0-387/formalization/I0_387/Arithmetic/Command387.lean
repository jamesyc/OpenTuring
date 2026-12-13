module
public import I0_387.Arithmetic.Handlers387
public import I0_387.Arithmetic.AXCommand
public import I0_387.Arithmetic.ProofPackets


@[expose] public section

/-! One internally coded command has exactly the command algebra used by
the proof-book compiler. This connects all five literal source handlers. -/
open OpenTuring.Search.CounterExpressions
namespace I0_387Native.Program
open OpenTuring.RegisterMachine.Observable (Closed)
open I0_387.SourceControl (sourceStep)
open I0_387Native.Physical OpenTuring.Internal OpenTuring.Arithmetic.Machine.Offset
open OpenTuring.Calculus.ProofCommands (Command ProofStore packModelCommand)
open OpenTuring.Search.CounterExpressions (modelTag)
open OpenTuring.Search.ModelScheduler (pendingInput nextIndex)
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
attribute [local irreducible] Seen At sourceStep bank modelTag
  I0_387.Source.revised I0_387.Source.choice

def stream (next queue : V) : Store V
  | 0 => next | 8 => queue | _ => 0

omit [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] in
theorem stream_write (n q t : V) : OpenTuring.Store.set (stream n q) 8 t = stream n t := by
  funext i
  rcases i with _|⟨_|⟨_|⟨_|⟨_|⟨_|⟨_|⟨_|⟨_|i⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp [stream,OpenTuring.Store.set]

omit [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] in
theorem command_bank (n q mode : V) (s : ProofStore V) :
    OpenTuring.Store.set (commandRegisters n q s) 3 mode = bank (stream n q) s.top s.stack s.operand s.cache mode := by
  funext i
  rcases i with _|⟨_|⟨_|⟨_|⟨_|⟨_|⟨_|⟨_|⟨_|i⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp [commandRegisters,bank,stream,OpenTuring.Store.set]

theorem bank_command (n q : V) (s : ProofStore V) :
    bank (stream n q) s.top s.stack s.operand s.cache 0 = commandRegisters n q s := by
  rw [←command_bank]
  exact write_read _ 3

def CommandOutcome (nodes : List (Nat × Nat)) (next queue : V) : Option (ProofStore V) → Prop
  | none => Stops (0 : V)
  | some s => AtCommand nodes next queue s

private theorem select_succ (fallback first : Nat) (rest : List Nat) (n : V) :
    selectSite fallback (first::rest) (n+1) = selectSite fallback rest n := by
  simp [selectSite,add_tsub_cancel_right]

private theorem select_nat (fallback : Nat) (exits : List Nat) (n : Nat) :
    selectSite fallback exits (n : V) = exits[n]?.getD fallback := by
  induction n generalizing exits with
  | zero => cases exits <;> simp [selectSite]
  | succ n ih =>
    cases exits with
    | nil => rfl
    | cons a rest => rw [Nat.cast_succ,select_succ]; exact ih rest

private theorem ax_site (n : V) : selectSite Handler.ax.site alternatives (n+4) = Handler.ax.site := by
  have four : (4 : V) = 1+1+1+1 := by norm_num
  have count : n+4 = n+1+1+1+1 := by rw [four]; simp [add_assoc]
  rw [count,alternatives,select_succ,select_succ,select_succ,select_succ]
  rfl

private theorem small_mode (n : Nat) (small : n ≤ 4) : (n : V)-4 = 0 :=
  sub_eq_zero_iff_le.mpr (Nat.cast_le.mpr small)

theorem revised_choice_code : I0_387.Source.choice.code (SymbolicCodes.modelOps (V := V)) =
    (CalculusConfig.revised.choiceCode : V) := by
  rw [SymbolicCodes.code_cast,CalculusConfig.revised_choice]
  rfl

theorem revised_rank_code : I0_387.Source.revised.rank.code (SymbolicCodes.modelOps (V := V)) =
    (CalculusConfig.revised.rankCode : V) := by
  rw [SymbolicCodes.code_cast,CalculusConfig.revised_rank]
  rfl

theorem AtCommand.run_packet {nodes n q tail s} (here : AtCommand nodes n q (s : ProofStore V))
    (closed : Closed sourceStep I0_387.physicalStep (fun x => x ∈ nodes))
    (cmd : Command V) (packed : packModelCommand cmd tail = pendingInput n q) :
    CommandOutcome nodes (nextIndex n q) tail (ProofCommands.execute CalculusConfig.revised cmd s) := by
  let next := nextIndex n q
  let base := stream next tail
  have sc := step_closed closed
  have decoded := here.decode sc
  dsimp only at decoded
  rw [←packed] at decoded
  cases cmd with
  | mp p =>
    have selected : selectSite Handler.ax.site alternatives (0 : V) = Handler.mp.site := by
      simpa [alternatives] using select_nat (V := V) Handler.ax.site alternatives 0
    have mode : (0 : V)-4 = 0 := by simp
    have input : Seen sourceStep nodes (0 : V) Handler.mp.site (bank base s.top s.stack (s.operand+p) s.cache 0) := by
      simpa only [packModelCommand,cantorLeft_pair,cantorRight_pair,selected,mode,command_bank,next,base] using decoded
    have ran := input.mp_bank base s.top s.stack (s.operand+p) s.cache 0 sc
    by_cases hit : s.cache = modelTag 4 0 s.top (s.operand+p)
    · simp only [ProofCommands.execute,ite_eq_left hit,CommandOutcome]
      rw [ite_eq_left hit] at ran
      change Seen sourceStep nodes (0 : V) fresh (commandRegisters next tail _)
      exact (bank_command next tail ⟨s.operand+p,cantor 0 s.stack,s.operand+p,0⟩) ▸ ran
    · simp only [ProofCommands.execute,ite_eq_right hit,CommandOutcome]
      rw [ite_eq_right hit] at ran
      change Seen sourceStep nodes (0 : V) fresh (commandRegisters next tail _)
      exact (bank_command next tail ⟨0,s.stack,s.operand+p,0⟩) ▸ ran
  | drop p =>
    have selected : selectSite Handler.ax.site alternatives (1 : V) = Handler.drop.site := by
      simpa [alternatives] using select_nat (V := V) Handler.ax.site alternatives 1
    have mode : (1 : V)-4 = 0 := by simp
    have input : Seen sourceStep nodes (0 : V) Handler.drop.site (bank base s.top s.stack (s.operand+p) s.cache 0) := by
      simpa only [packModelCommand,cantorLeft_pair,cantorRight_pair,selected,mode,command_bank,next,base] using decoded
    have ran := input.drop_bank base s.top s.stack (s.operand+p) s.cache 0 sc
    change Seen sourceStep nodes (0 : V) fresh (commandRegisters next tail _)
    exact (bank_command next tail ⟨s.cache,cantor s.top s.stack,s.operand+p,s.cache⟩) ▸ ran
  | nip p =>
    have selected : selectSite Handler.ax.site alternatives (2 : V) = Handler.nip.site := by
      simpa [alternatives] using select_nat (V := V) Handler.ax.site alternatives 2
    have mode : (2 : V)-4 = 0 := small_mode 2 (by decide)
    have input : Seen sourceStep nodes (0 : V) Handler.nip.site (bank base s.top s.stack (s.operand+p) s.cache 0) := by
      simpa only [packModelCommand,cantorLeft_pair,cantorRight_pair,selected,mode,command_bank,next,base] using decoded
    have ran := input.nip_bank base s.top s.stack (s.operand+p) s.cache 0 closed
    by_cases hit : s.cache = 1
    · simpa only [ProofCommands.execute,ite_eq_left hit,CommandOutcome] using ran
    · simp only [ProofCommands.execute,ite_eq_right hit,CommandOutcome]
      rw [ite_eq_right hit] at ran
      change Seen sourceStep nodes (0 : V) fresh (commandRegisters next tail _)
      exact (bank_command next tail
        ⟨s.top,(cantorDecode s.stack).2,s.operand+p,(cantorDecode s.stack).1⟩) ▸ ran
  | extra p =>
    have selected : selectSite Handler.ax.site alternatives (3 : V) = Handler.extra.site := by
      simpa [alternatives] using select_nat (V := V) Handler.ax.site alternatives 3
    have mode : (3 : V)-4 = 0 := small_mode 3 (by decide)
    have input : Seen sourceStep nodes (0 : V) Handler.extra.site (bank base s.top s.stack (s.operand+p) s.cache 0) := by
      simpa only [packModelCommand,cantorLeft_pair,cantorRight_pair,selected,mode,command_bank,next,base] using decoded
    have ran := input.extra_command base s.top s.stack (s.operand+p) s.cache sc
    rw [revised_choice_code,revised_rank_code] at ran
    change Seen sourceStep nodes (0 : V) fresh (commandRegisters next tail _)
    exact (bank_command next tail ⟨(CalculusConfig.revised.rankCode : V),
      cantor (CalculusConfig.revised.choiceCode : V) (cantor s.top s.stack),0,0⟩) ▸ ran
  | ax mode p y formula =>
    have input : Seen sourceStep nodes (0 : V) Handler.ax.site
        (bank (OpenTuring.Store.set base 8 (cantor y (cantor formula tail))) s.top s.stack (s.operand+p) s.cache mode) := by
      simpa only [packModelCommand,cantorLeft_pair,cantorRight_pair,ax_site,add_tsub_cancel_right,
        command_bank,stream_write,next,base] using decoded
    have ran := input.ax_result base s.top s.stack (s.operand+p) s.cache mode y formula tail sc
    rw [stream_write] at ran
    change Seen sourceStep nodes (0 : V) fresh (commandRegisters next tail _)
    have zeroOperand : (ProofCommands.axioms CalculusConfig.revised mode y formula
        {s with operand := s.operand+p}).operand = 0 := rfl
    have zeroCache : (ProofCommands.axioms CalculusConfig.revised mode y formula
        {s with operand := s.operand+p}).cache = 0 := rfl
    have shape := bank_command next tail (ProofCommands.axioms CalculusConfig.revised mode y formula
      {s with operand := s.operand+p})
    rw [zeroOperand,zeroCache] at shape
    exact shape ▸ ran

theorem command_defined (nodes : List (Nat × Nat)) :
    𝚺ᴬ₁-Relation₃[V] (fun n q code => AtCommand nodes n q (ProofCommands.storeDecode code)) := by
  let regs (code : V) := commandRegisters (cantorLeft code) (cantorLeft (cantorRight code))
    (ProofCommands.storeDecode (cantorRight (cantorRight code)))
  have graphs (i : Nat) : 𝚺ᴬ₁-Function₁[V] (fun code => regs code i) := by
    rcases i with _|⟨_|⟨_|⟨_|⟨_|⟨_|⟨_|⟨_|⟨_|i⟩⟩⟩⟩⟩⟩⟩⟩ <;>
      dsimp [regs,commandRegisters,ProofCommands.storeDecode] <;> definability
  have field := seen_defined sourceStep nodes (0 : V) fresh regs graphs
  have input : 𝚺ᴬ₁.DefinableFunction (V := V)
      (fun v : Fin 3 → V => cantor (v 0) (cantor (v 1) (v 2))) := by definability
  simpa only [regs,cantorLeft_pair,cantorRight_pair,AtCommand] using
    Bounding.HierarchySymbol.DefinablePred.comp field input

end I0_387Native.Program
