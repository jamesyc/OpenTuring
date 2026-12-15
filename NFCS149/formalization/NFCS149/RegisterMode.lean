module

public import NFCS149.MacroCertificate

/-! Exact native control loops used by the cold normalization.
Every result here holds in the program cut before selecting W, so the
unmaterialized outer register is never read during these finite runs.
-/
@[expose] public section
namespace NFCS149.RegisterMode
open OpenTuring OpenTuring.RegisterMachine OpenTuring.RegisterMachine.Macros
open OpenTuring.Encoding.Pairing
open NFCS149.RegisterProgram NFCS149.RegisterMacros

/-- The first comparison phase subtracts the cache from both registers when
its value does not exceed T. -/
theorem compare_prefix (cache excess r b stack w : Nat) :
    Walk beforeWordProgram ⟨label 1944, bank 0 (cache + excess) r b cache 0 stack w⟩
      ⟨label 1946, bank 0 excess r b 0 0 stack w⟩ := by
  induction cache with
  | zero =>
      simpa only [Nat.zero_add] using Walk.zero MacroCertificate.cold_instruction_1944
        (bank 0 excess r b 0 0 stack w) rfl
  | succ cache ih =>
      refine (Walk.dec MacroCertificate.cold_instruction_1944 _ cache rfl).trans ?_
      rw [set_C]
      refine (Walk.dec MacroCertificate.cold_instruction_1943 _ (cache + excess) ?_).trans ?_
      · change cache + 1 + excess = cache + excess + 1
        omega
      · rw [set_T]
        exact ih

/-- With B=C=0, the second comparison phase drains T completely. -/
theorem compare_zero_parameter (top r stack w : Nat) :
    Walk beforeWordProgram ⟨label 1946, bank 0 top r 0 0 0 stack w⟩
      ⟨label 1951, bank 0 0 r 0 0 0 stack w⟩ := by
  induction top with
  | zero =>
      exact (Walk.zero MacroCertificate.cold_instruction_1946 _ rfl).trans
        (Walk.zero MacroCertificate.cold_instruction_1948 _ rfl)
  | succ top ih =>
      refine (Walk.zero MacroCertificate.cold_instruction_1946 _ rfl).trans ?_
      refine (Walk.dec MacroCertificate.cold_instruction_1948 _ top rfl).trans ?_
      rw [set_T]
      exact (Walk.zero MacroCertificate.cold_instruction_1944 _ rfl).trans ih

/-- A failed zero-parameter comparison reaches the pop code with clean scratch
registers and cannot enter the alarm halt. -/
theorem compare_zero_exit (r stack w : Nat) :
    Walk beforeWordProgram ⟨label 1951, bank 0 0 r 0 0 0 stack w⟩
      ⟨label 1978, bank 0 0 r 0 0 0 stack w⟩ :=
  (Walk.zero MacroCertificate.cold_instruction_1951 _ rfl).trans
    ((Walk.zero MacroCertificate.cold_instruction_1949 _ rfl).trans
      ((Walk.zero MacroCertificate.cold_instruction_1971 _ rfl).trans
        (Walk.zero MacroCertificate.cold_instruction_1977 _ rfl)))

/-- Pop one packed value into the cache, retaining all other register values. -/
theorem pop_cache (top r b head tail w : Nat) :
    Walk beforeWordProgram ⟨label 1978, bank 0 top r b 0 0 (Cantor.pair head tail) w⟩
      ⟨label 0, bank 0 top r b head 0 tail w⟩ := by
  have pop := unpair_stack MacroCertificate.cold_unpair_1978 top r b 0 (Cantor.pair head tail) w
  rw [Cantor.unpair_pair] at pop
  refine pop.trans ?_
  have view : TwoView (fun l c => bank 0 top r b c l tail w) 5 4 := by
    constructor <;> intros <;> first | rfl | simp only [set_L, set_C]
  simpa only [Nat.zero_add] using Macros.move MacroCertificate.cold_move_1986.1
    MacroCertificate.cold_move_1986.2 _ view head 0

/-- The nonempty-stack test restores the tested unit before issuing W.
This is valid for any positive numerical stack, without decoding its tail. -/
theorem resume_positive (top r b cache stack w : Nat) (positive : 0 < stack) :
    Walk beforeWordProgram ⟨label 0, bank 0 top r b cache 0 stack w⟩
      ⟨label 8, bank 0 top r b cache 0 stack w⟩ := by
  obtain ⟨n, rfl⟩ : ∃ n, stack = n + 1 := ⟨stack - 1, by omega⟩
  refine (Walk.dec MacroCertificate.cold_instruction_0 _ n rfl).trans ?_
  rw [set_S]
  refine (Walk.inc MacroCertificate.cold_instruction_1 _).trans ?_
  have getO : bank 0 top r b cache 0 n w 0 = 0 := rfl
  rw [getO, set_O]
  have view : TwoView (fun o s => bank o top r b cache 0 s w) 0 6 := by
    constructor <;> intros <;> first | rfl | simp only [set_O, set_S]
  exact Macros.move MacroCertificate.cold_move_3002.1 MacroCertificate.cold_move_3002.2 _ view 1 n

/-- The rank-zero automatic comparison, with zero parameter, discards its
unretained top and advances to the first W selector. -/
theorem cold_compare_pop (top cache head tail w : Nat)
    (bounded : cache ≤ 2 * Cantor.pair 0 top) (nonempty : 0 < tail) :
    Walk beforeWordProgram ⟨label 1909, bank 0 top 0 0 cache 0 (Cantor.pair head tail) w⟩
      ⟨label 8, bank 0 0 0 0 head 0 tail w⟩ := by
  refine (push_b MacroCertificate.cold_push_1909 top 0 0 cache (Cantor.pair head tail) w).trans ?_
  refine (star MacroCertificate.cold_star_1925 0 0 0 cache top (Cantor.pair head tail) w).trans ?_
  have shape : 2 * Cantor.pair 0 top = cache + (2 * Cantor.pair 0 top - cache) := by omega
  rw [shape]
  refine (compare_prefix cache (2 * Cantor.pair 0 top - cache) 0 0 (Cantor.pair head tail) w).trans ?_
  refine (compare_zero_parameter _ 0 (Cantor.pair head tail) w).trans ?_
  refine (compare_zero_exit 0 (Cantor.pair head tail) w).trans ?_
  exact (pop_cache 0 0 0 head tail w).trans (resume_positive 0 0 0 head tail w nonempty)


/-- Forget the W guard after a finite cold run. -/
theorem original {before after : State Register Label}
    (run : Walk beforeWordProgram before after) : Walk program before after := by
  obtain ⟨duration, run⟩ := run
  exact ⟨duration, advance_guardRegisters run⟩

private theorem zero_prepare (cache stack w : Nat) :
    Walk beforeWordProgram ⟨label 1909, bank 0 0 0 0 cache 0 stack w⟩
      ⟨label 1944, bank 0 0 0 0 cache 0 stack w⟩ :=
  (push_b MacroCertificate.cold_push_1909 0 0 0 cache stack w).trans
    (star MacroCertificate.cold_star_1925 0 0 0 cache 0 stack w)

/-- With top and parameter both zero, all possible cache values terminate at
zero output. The backward control edge removes two cache units each time. -/
theorem zero_mode_clear (cache stack w : Nat) :
    Walk beforeWordProgram ⟨label 1944, bank 0 0 0 0 cache 0 stack w⟩
      ⟨label 1978, bank 0 0 0 0 0 0 stack w⟩ := by
  induction cache using Nat.strongRecOn with
  | ind cache ih =>
    cases cache with
    | zero =>
        exact (Walk.zero MacroCertificate.cold_instruction_1944 _ rfl).trans
          ((compare_zero_parameter 0 0 stack w).trans (compare_zero_exit 0 stack w))
    | succ cache =>
        refine (Walk.dec MacroCertificate.cold_instruction_1944 _ cache rfl).trans ?_
        rw [set_C]
        refine (Walk.zero MacroCertificate.cold_instruction_1943 _ rfl).trans ?_
        cases cache with
        | zero => exact compare_zero_exit 0 stack w
        | succ cache =>
            refine (Walk.zero MacroCertificate.cold_instruction_1951 _ rfl).trans ?_
            refine (Walk.dec MacroCertificate.cold_instruction_1949 _ cache rfl).trans ?_
            rw [set_C]
            refine (Walk.zero MacroCertificate.cold_instruction_29 _ rfl).trans ?_
            exact (zero_prepare cache stack w).trans (ih cache (by omega))

/-- The zero-top comparison performed immediately after installation is safe
for an arbitrary old cache, including values too large to evaluate literally. -/
theorem zero_compare_pop (cache head tail w : Nat) (nonempty : 0 < tail) :
    Walk beforeWordProgram ⟨label 1909, bank 0 0 0 0 cache 0 (Cantor.pair head tail) w⟩
      ⟨label 8, bank 0 0 0 0 head 0 tail w⟩ :=
  (zero_prepare cache (Cantor.pair head tail) w).trans
    ((zero_mode_clear cache (Cantor.pair head tail) w).trans
      ((pop_cache 0 0 0 head tail w).trans (resume_positive 0 0 0 head tail w nonempty)))

end NFCS149.RegisterMode
