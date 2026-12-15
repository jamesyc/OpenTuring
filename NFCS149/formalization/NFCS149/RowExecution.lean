module

public import OpenTuring.RegisterMachine.CantorStack.RowLoop
public import NFCS149.PostfixData
public import NFCS149.MacroCertificate
public import NFCS149.Commands

/-! The seven actual postfix instruction blocks compute the source rows.
The proofs are unbounded in every register value and preserve arbitrary
encoded stack exteriors; finite certificates provide only instruction shapes.
-/

@[expose] public section
namespace NFCS149.RowExecution
open OpenTuring OpenTuring.RegisterMachine OpenTuring.RegisterMachine.Macros
open OpenTuring.Encoding.Pairing OpenTuring.Encoding.Postfix
open NFCS149.RegisterProgram NFCS149.RegisterMacros NFCS149.Postfix

/-- The already checked symbolic row evaluation specializes to the script's
numeric token stream. -/
theorem row_evaluates (row : Calculus.Row) (r b c : Nat) :
    run (fun _ : Unit => fun x : Nat => x + 1) (fun _ : Unit => Calculus.I)
      (Script.tokens (PostfixData.script row) r b c) [] = some [Calculus.value row r b c] := by
  have evaluation := Calculus.literal_substitution row (Calculus.inputs r b c)
  rw [PostfixData.letters_checked] at evaluation
  simpa only [Option.bind_some, List.map_map, Function.comp_def, Script.tokens, Symbol.token_eq_map,
    Calculus.value] using evaluation

/-- Execute one literal row above any old top and encoded stack. -/
theorem row_walk_for {execution : Program Register Label} (row : Calculus.Row)
    (code : Script.Code (PostfixData.script row) (PostfixData.entry row) (PostfixData.finish row) execution)
    (top r b c stack w : Nat) :
    Walk execution ⟨label (PostfixData.entry row), bank 0 top r b c 0 stack w⟩
      ⟨label (PostfixData.finish row),
        bank 0 (Calculus.value row r b c) r b c 0 (Cantor.pair top stack) w⟩ := by
  have framed := run_frame (fun _ : Unit => fun x : Nat => x + 1) (fun _ : Unit => Calculus.I)
    (Script.tokens (PostfixData.script row) r b c) (row_evaluates row r b c) [top]
  simp only [List.nil_append, List.cons_append] at framed
  exact (script_walk code r b c w stack
    (by simp : [top] ≠ []) framed).2

/-- Six retained values, newest first. -/
def six (r b c : Nat) : List Nat :=
  [.transitivity, .composition, .congruence, .extensional, .tester, .konst].map
    (fun row => Calculus.value row r b c)

/-- All seven literal row bodies, with the last result still held in T. -/
theorem batch_for {execution : Program Register Label}
    (rowsCode : ∀ row, Script.Code (PostfixData.script row) (PostfixData.entry row)
      (PostfixData.finish row) execution) (top r b c stack w : Nat) :
    Walk execution ⟨label 30000, bank 0 top r b c 0 stack w⟩
      ⟨label 3000, bank 0 (Calculus.value .cantorian r b c) r b c 0
        (Cantor.pack (six r b c) (Cantor.pair top stack)) w⟩ := by
  refine (row_walk_for .konst (rowsCode .konst) top r b c stack w).trans ?_
  refine (row_walk_for .tester (rowsCode .tester) _ r b c _ w).trans ?_
  refine (row_walk_for .extensional (rowsCode .extensional) _ r b c _ w).trans ?_
  refine (row_walk_for .congruence (rowsCode .congruence) _ r b c _ w).trans ?_
  refine (row_walk_for .composition (rowsCode .composition) _ r b c _ w).trans ?_
  refine (row_walk_for .transitivity (rowsCode .transitivity) _ r b c _ w).trans ?_
  exact row_walk_for .cantorian (rowsCode .cantorian) _ r b c _ w

private theorem kept_zero (b c : Nat) : Commands.kept 0 b c = six 0 b c := rfl
private theorem kept_positive (r b c : Nat) :
    Commands.kept (r + 1) b c = Calculus.value .cantorian (r + 1) b c :: six (r + 1) b c := by
  simp [Commands.kept, Commands.retainedRows, Calculus.rowOrder, six]

/-- The actual rank loop computes precisely the source generation order.
The rank-zero Cantorian row is still held in T at the comparison entry;
it has not been inserted into the retained stack. -/
theorem batch_loop_for {execution : Program Register Label}
    (rowsCode : ∀ row, Script.Code (PostfixData.script row) (PostfixData.entry row)
      (PostfixData.finish row) execution)
    (loopRow : execution (label 3000) = .decNZ 2 (label 1909) (label 1800))
    (cacheRow : execution (label 1800) = .inc 4 (label 30000))
    (rank cache top b stack w : Nat) :
    Walk execution ⟨label 30000, bank 0 top rank b (cache + 1) 0 stack w⟩
      ⟨label 1909, bank 0 (Calculus.value .cantorian 0 b (cache + rank + 1)) 0 b
        (cache + rank + 1) 0
        (Cantor.pack (Commands.rows.generate cache b rank) (Cantor.pair top stack)) w⟩ := 
  CantorStack.rank_loop Commands.rows (Calculus.value .cantorian) six
    kept_zero kept_positive (batch_for rowsCode) loopRow cacheRow rank cache top b stack w

/-- Native execution of the complete generator with all eight registers. -/
theorem batch_loop (rank cache top b stack w : Nat) :
    Walk program ⟨label 30000, bank 0 top rank b (cache + 1) 0 stack w⟩
      ⟨label 1909, bank 0 (Calculus.value .cantorian 0 b (cache + rank + 1)) 0 b
        (cache + rank + 1) 0
        (Cantor.pack (Commands.rows.generate cache b rank) (Cantor.pair top stack)) w⟩ :=
  batch_loop_for PostfixData.code_checked MacroCertificate.instruction_3000
    MacroCertificate.instruction_1800 rank cache top b stack w

/-- The same complete generator run stops before any attempt to select W.
In particular an arbitrary ghost W value is preserved throughout this run. -/
theorem cold_batch_loop (rank cache top b stack w : Nat) :
    Walk beforeWordProgram ⟨label 30000, bank 0 top rank b (cache + 1) 0 stack w⟩
      ⟨label 1909, bank 0 (Calculus.value .cantorian 0 b (cache + rank + 1)) 0 b
        (cache + rank + 1) 0
        (Cantor.pack (Commands.rows.generate cache b rank) (Cantor.pair top stack)) w⟩ :=
  batch_loop_for (fun row => Script.code_cold (PostfixData.code_checked row))
    MacroCertificate.cold_instruction_3000 MacroCertificate.cold_instruction_1800
    rank cache top b stack w

/-- The cold entry constructs H(cache), then executes the full generation
loop while the guard prevents every read or write of W. -/
theorem cold_entry_generation (rank cache stack w : Nat) :
    Walk beforeWordProgram ⟨label 2011, bank 0 0 rank 0 cache 0 stack w⟩
      ⟨label 1909, bank 0 (Calculus.value .cantorian 0 0 (cache + rank + 1)) 0 0
        (cache + rank + 1) 0
        (Cantor.pack (Commands.rows.generate cache 0 rank) (Cantor.pair (Calculus.H cache) stack)) w⟩ := by
  refine (push_c MacroCertificate.cold_push_2011 0 rank 0 cache stack w).trans ?_
  refine (star MacroCertificate.cold_star_2027 cache rank 0 cache 0 stack w).trans ?_
  refine (Walk.inc MacroCertificate.cold_instruction_2045 _).trans ?_
  have topValue : bank 0 (2 * Cantor.pair cache 0) rank 0 cache 0 stack w 1 =
      2 * Cantor.pair cache 0 := rfl
  rw [topValue, set_T]
  refine (Walk.inc MacroCertificate.cold_instruction_1800 _).trans ?_
  have cacheValue : bank 0 (2 * Cantor.pair cache 0 + 1) rank 0 cache 0 stack w 4 = cache := rfl
  rw [cacheValue, set_C]
  exact cold_batch_loop rank cache (Calculus.H cache) 0 stack w

end NFCS149.RowExecution
