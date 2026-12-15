module
public import NFCS149.RegisterCompare
public import NFCS149.RegisterWord
public import NFCS149.RowExecution
public import OpenTuring.Search.CommandPlans

/-! Exact execution of every decoded source command by the actual native
register program. Alarm observations occur before a pop changes the cache. -/
@[expose] public section
namespace NFCS149.RegisterCommand
open OpenTuring OpenTuring.RegisterMachine OpenTuring.RegisterMachine.Macros
open OpenTuring.Encoding.Pairing OpenTuring.Search.ProofCommands
open NFCS149.RegisterProgram NFCS149.RegisterMacros

abbrev SourceState := OpenTuring.Search.ProofCommands.State

def native (pc : Nat) (s : SourceState) (word : Nat) : OpenTuring.RegisterMachine.State Register Label :=
  ⟨label pc, bank 0 s.top 0 s.parameter s.cache 0 (Cantor.pack s.stack 0) word⟩

theorem pack_view (values : List Nat) :
    Cantor.pack values 0 = Cantor.pair (values.headD 0) (Cantor.pack values.tail 0) := by
  cases values <;> rfl

/-- Both Cantor fields are decoded, with the second accumulated in B. -/
theorem fields (top parameter cache stack tag immediate word : Nat) :
    Walk program ⟨label 8, bank 0 top 0 parameter cache 0 stack
      (Cantor.pair tag (Cantor.pair immediate word))⟩
      ⟨label 28, bank 0 top tag (parameter + immediate) cache 0 stack word⟩ := by
  have first := RegisterWord.first_field top 0 parameter cache stack (Cantor.pair tag (Cantor.pair immediate word))
  simp only [Cantor.unpair_pair, Nat.zero_add] at first
  have second := RegisterWord.second_field top tag parameter cache stack (Cantor.pair immediate word)
  simp only [Cantor.unpair_pair] at second
  exact first.trans second

/-- The emit prelude and rank loop construct the exact retained source list;
the automatic comparison discards the unretained last row. -/
theorem emit_to_pop (top parameter cache rank stack word : Nat) :
    Walk program ⟨label 2000, bank 0 top rank parameter cache 0 stack word⟩
      ⟨label 1978, bank 0 0 0 0 0 0
        (Cantor.pack (Commands.rows.generate cache parameter rank)
          (Cantor.pair (Calculus.H cache) (Cantor.pair top stack))) word⟩ := by
  refine (push_zero MacroCertificate.push_2000 top rank parameter cache stack word).trans ?_
  refine (push_c MacroCertificate.push_2011 0 rank parameter cache (Cantor.pair top stack) word).trans ?_
  refine (star MacroCertificate.star_2027 cache rank parameter cache 0 (Cantor.pair top stack) word).trans ?_
  refine (Walk.inc MacroCertificate.instruction_2045 _).trans ?_
  have getT : bank 0 (2 * Cantor.pair cache 0) rank parameter cache 0 (Cantor.pair top stack) word 1 =
      2 * Cantor.pair cache 0 := rfl
  rw [getT, set_T]
  refine (Walk.inc MacroCertificate.instruction_1800 _).trans ?_
  have getC : bank 0 (2 * Cantor.pair cache 0 + 1) rank parameter cache 0 (Cantor.pair top stack) word 4 = cache := rfl
  rw [getC, set_C]
  refine (RowExecution.batch_loop rank cache (Calculus.H cache) parameter (Cantor.pair top stack) word).trans ?_
  have finish := RegisterMode.original (RegisterCompare.compare
    (Calculus.value .cantorian 0 parameter (cache + rank + 1)) parameter (cache + rank + 1)
    (Cantor.pack (Commands.rows.generate cache parameter rank)
      (Cantor.pair (Calculus.H cache) (Cantor.pair top stack))) word)
  simpa only [ite_eq_right (Calculus.last_row_comparison_misses parameter (cache + rank + 1))] using finish

/-- A source command that does not observe the alarm reaches the exact source
successor, stopping before the stack/refill test at program address zero. -/
theorem command_walk (s : SourceState) (command : Command) (word : Nat)
    (safe : ∀ immediate, command = .pop immediate → s.cache ≠ 2) :
    Walk program (native 8 s (command.encode word))
      (native 0 (step Commands.rows Calculus.E s command) word) := by
  rcases s with ⟨top, values, cache, parameter⟩
  cases command with
  | pop immediate =>
      refine (fields top parameter cache (Cantor.pack values 0) 0 immediate word).trans ?_
      refine (Walk.zero MacroCertificate.instruction_28 _ rfl).trans ?_
      refine (RegisterWord.safe_alarm top 0 (parameter + immediate) cache (Cantor.pack values 0) word
        (safe immediate rfl)).trans ?_
      rw [pack_view values]
      exact RegisterMode.original (RegisterMode.pop_cache top 0 (parameter + immediate)
        (values.headD 0) (Cantor.pack values.tail 0) word)
  | compare immediate =>
      refine (fields top parameter cache (Cantor.pack values 0) 1 immediate word).trans ?_
      refine (Walk.dec MacroCertificate.instruction_28 _ 0 rfl).trans ?_
      rw [set_R]
      refine (Walk.zero MacroCertificate.instruction_29 _ rfl).trans ?_
      refine (RegisterMode.original (RegisterCompare.compare top (parameter + immediate) cache (Cantor.pack values 0) word)).trans ?_
      rw [pack_view values]
      exact RegisterMode.original (RegisterMode.pop_cache
        (if cache = Calculus.E top (parameter + immediate) then parameter + immediate else 0)
        0 0 (values.headD 0) (Cantor.pack values.tail 0) word)
  | emit immediate rank =>
      refine (fields top parameter cache (Cantor.pack values 0) (rank + 2) immediate word).trans ?_
      refine (Walk.dec MacroCertificate.instruction_28 _ (rank + 1) rfl).trans ?_
      rw [set_R]
      refine (Walk.dec MacroCertificate.instruction_29 _ rank rfl).trans ?_
      rw [set_R]
      refine (emit_to_pop top (parameter + immediate) cache rank (Cantor.pack values 0) word).trans ?_
      let produced := Commands.rows.generate cache (parameter + immediate) rank ++
        Calculus.H cache :: top :: values
      have encoded : Cantor.pack (Commands.rows.generate cache (parameter + immediate) rank)
          (Cantor.pair (Calculus.H cache) (Cantor.pair top (Cantor.pack values 0))) =
          Cantor.pair (produced.headD 0) (Cantor.pack produced.tail 0) := by
        rw [← Cantor.pack_cons, ← Cantor.pack_cons, ← Cantor.pack_append]
        exact pack_view produced
      rw [encoded]
      exact RegisterMode.original (RegisterMode.pop_cache 0 0 0 (produced.headD 0) (Cantor.pack produced.tail 0) word)

/-- The three literal cache tests enter the program's only halt at value two. -/
theorem alarm_walk (top parameter stack word : Nat) :
    Walk program ⟨label 1971, bank 0 top 0 parameter 2 0 stack word⟩
      ⟨label 1976, bank 0 top 0 parameter 0 0 stack word⟩ := by
  refine (Walk.dec MacroCertificate.instruction_1971 _ 1 rfl).trans ?_
  rw [set_C]
  refine (Walk.dec MacroCertificate.instruction_1972 _ 0 rfl).trans ?_
  rw [set_C]
  exact Walk.zero MacroCertificate.instruction_1973 _ rfl

theorem command_halts (s : SourceState) (immediate word : Nat) (observed : s.cache = 2) :
    PartialRun.Halts (OpenTuring.RegisterMachine.step program)
      (native 8 s ((Command.pop immediate).encode word)) := by
  rcases s with ⟨top, values, cache, parameter⟩
  change cache = 2 at observed
  subst cache
  have run := (fields top parameter 2 (Cantor.pack values 0) 0 immediate word).trans
    ((Walk.zero MacroCertificate.instruction_28 _ rfl).trans
      (alarm_walk top (parameter + immediate) (Cantor.pack values 0) word))
  obtain ⟨n, run⟩ := run
  exact ⟨n, _, run, by simp [OpenTuring.RegisterMachine.step, MacroCertificate.instruction_1976]⟩

end NFCS149.RegisterCommand
