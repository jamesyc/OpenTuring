module
public import NFCS149.RegisterMode
public import NFCS149.Calculus

/-! Total native MODE comparison. This proves the destructive comparison,
including both excess-cache backward edges, for arbitrary natural inputs. -/
@[expose] public section
namespace NFCS149.RegisterCompare
open OpenTuring OpenTuring.RegisterMachine OpenTuring.RegisterMachine.Macros
open OpenTuring.Encoding.Pairing
open NFCS149.RegisterProgram NFCS149.RegisterMacros

private theorem prepare (top parameter cache stack word : Nat) :
    Walk beforeWordProgram ⟨label 1909, bank 0 top 0 parameter cache 0 stack word⟩
      ⟨label 1944, bank 0 (2 * Cantor.pair parameter top) 0 parameter cache 0 stack word⟩ :=
  (push_b MacroCertificate.cold_push_1909 top 0 parameter cache stack word).trans
    (star MacroCertificate.cold_star_1925 parameter 0 parameter cache top stack word)

private theorem overflow (top remaining parameter stack word : Nat) :
    Walk beforeWordProgram ⟨label 1944, bank 0 top 0 parameter (top + remaining + 1) 0 stack word⟩
      ⟨label 1951, bank 0 0 0 parameter remaining 0 stack word⟩ := by
  induction top with
  | zero =>
      refine (Walk.dec MacroCertificate.cold_instruction_1944 _ remaining (by change 0 + remaining + 1 = remaining + 1; omega)).trans ?_
      rw [set_C]
      exact Walk.zero MacroCertificate.cold_instruction_1943 _ rfl
  | succ top ih =>
      refine (Walk.dec MacroCertificate.cold_instruction_1944 _ (top + remaining + 1) ?_).trans ?_
      · change top + 1 + remaining + 1 = top + remaining + 1 + 1
        omega
      · rw [set_C]
        refine (Walk.dec MacroCertificate.cold_instruction_1943 _ top rfl).trans ?_
        rw [set_T]
        exact ih

private theorem drain_top (top stack word : Nat) :
    Walk beforeWordProgram ⟨label 1948, bank 0 top 0 0 0 0 stack word⟩
      ⟨label 1951, bank 0 0 0 0 0 0 stack word⟩ := by
  induction top with
  | zero => exact Walk.zero MacroCertificate.cold_instruction_1948 _ rfl
  | succ top ih =>
      refine (Walk.dec MacroCertificate.cold_instruction_1948 _ top rfl).trans ?_
      rw [set_T]
      exact (Walk.zero MacroCertificate.cold_instruction_1944 _ rfl).trans
        ((Walk.zero MacroCertificate.cold_instruction_1946 _ rfl).trans ih)

private theorem finish_low (top parameter stack word : Nat) :
    Walk beforeWordProgram ⟨label 1946, bank 0 top 0 parameter 0 0 stack word⟩
      ⟨label 1978, bank 0 0 0 0 0 0 stack word⟩ := by
  have view : TwoView (fun b t => bank 0 t 0 b 0 0 stack word) 3 1 := by
    constructor <;> intros <;> first | rfl | simp only [set_B, set_T]
  refine (Macros.double MacroCertificate.cold_instruction_1946 MacroCertificate.cold_instruction_1947
    MacroCertificate.cold_instruction_4000 _ view parameter top).trans ?_
  exact (drain_top _ stack word).trans (RegisterMode.compare_zero_exit 0 stack word)

private theorem parameter_to_top (parameter cache stack word : Nat) :
    Walk beforeWordProgram ⟨label 1951, bank 0 0 0 parameter cache 0 stack word⟩
      ⟨label 1949, bank 0 parameter 0 0 cache 0 stack word⟩ := by
  have view : TwoView (fun b t => bank 0 t 0 b cache 0 stack word) 3 1 := by
    constructor <;> intros <;> first | rfl | simp only [set_B, set_T]
  simpa only [Nat.zero_add] using Macros.move MacroCertificate.cold_instruction_1951
    MacroCertificate.cold_instruction_1952 _ view parameter 0

private theorem finish_equal (parameter stack word : Nat) :
    Walk beforeWordProgram ⟨label 1951, bank 0 0 0 parameter 0 0 stack word⟩
      ⟨label 1978, bank 0 parameter 0 0 0 0 stack word⟩ :=
  (parameter_to_top parameter 0 stack word).trans
    ((Walk.zero MacroCertificate.cold_instruction_1949 _ rfl).trans
      ((Walk.zero MacroCertificate.cold_instruction_1971 _ rfl).trans
        (Walk.zero MacroCertificate.cold_instruction_1977 _ rfl)))

private theorem restart (parameter cache stack word : Nat) :
    Walk beforeWordProgram ⟨label 1951, bank 0 0 0 parameter (cache + 1) 0 stack word⟩
      ⟨label 1909, bank 0 parameter 0 0 cache 0 stack word⟩ := by
  refine (parameter_to_top parameter (cache + 1) stack word).trans ?_
  refine (Walk.dec MacroCertificate.cold_instruction_1949 _ cache rfl).trans ?_
  rw [set_C]
  exact Walk.zero MacroCertificate.cold_instruction_29 _ rfl

/-- A comparison with zero parameter returns zero for every incoming cache. -/
theorem zero_parameter (top cache stack word : Nat) :
    Walk beforeWordProgram ⟨label 1909, bank 0 top 0 0 cache 0 stack word⟩
      ⟨label 1978, bank 0 0 0 0 0 0 stack word⟩ := by
  refine (prepare top 0 cache stack word).trans ?_
  by_cases low : cache ≤ 2 * Cantor.pair 0 top
  · have shape : 2 * Cantor.pair 0 top = cache + (2 * Cantor.pair 0 top - cache) := by omega
    rw [shape]
    exact (RegisterMode.compare_prefix cache _ 0 0 stack word).trans (finish_low _ 0 stack word)
  · obtain ⟨remaining, shape⟩ : ∃ remaining, cache = 2 * Cantor.pair 0 top + remaining + 1 :=
      ⟨cache - 2 * Cantor.pair 0 top - 1, by omega⟩
    rw [shape]
    refine (overflow _ remaining 0 stack word).trans ?_
    cases remaining with
    | zero => exact finish_equal 0 stack word
    | succ remaining =>
        exact (restart 0 remaining stack word).trans
          ((prepare 0 0 remaining stack word).trans (RegisterMode.zero_mode_clear remaining stack word))

/-- The native MODE routine implements equality with the numerical implication
constructor, clears C and B, and never takes the alarm branch itself. -/
theorem compare (top parameter cache stack word : Nat) :
    Walk beforeWordProgram ⟨label 1909, bank 0 top 0 parameter cache 0 stack word⟩
      ⟨label 1978, bank 0 (if cache = Calculus.E top parameter then parameter else 0)
        0 0 0 0 stack word⟩ := by
  refine (prepare top parameter cache stack word).trans ?_
  by_cases low : cache ≤ 2 * Cantor.pair parameter top
  · have mismatch : cache ≠ Calculus.E top parameter := by
      change cache ≠ 2 * Cantor.pair parameter top + 1
      omega
    rw [ite_eq_right mismatch]
    have shape : 2 * Cantor.pair parameter top = cache + (2 * Cantor.pair parameter top - cache) := by omega
    rw [shape]
    exact (RegisterMode.compare_prefix cache _ 0 parameter stack word).trans
      (finish_low _ parameter stack word)
  · obtain ⟨remaining, shape⟩ : ∃ remaining, cache = 2 * Cantor.pair parameter top + remaining + 1 :=
      ⟨cache - 2 * Cantor.pair parameter top - 1, by omega⟩
    rw [shape]
    refine (overflow _ remaining parameter stack word).trans ?_
    cases remaining with
    | zero =>
        have equal : 2 * Cantor.pair parameter top + 0 + 1 = Calculus.E top parameter := by
          change 2 * Cantor.pair parameter top + 0 + 1 = 2 * Cantor.pair parameter top + 1
          omega
        rw [ite_eq_left equal]
        exact finish_equal parameter stack word
    | succ remaining =>
        have mismatch : 2 * Cantor.pair parameter top + (remaining + 1) + 1 ≠ Calculus.E top parameter := by
          change 2 * Cantor.pair parameter top + (remaining + 1) + 1 ≠ 2 * Cantor.pair parameter top + 1
          omega
        rw [ite_eq_right mismatch]
        exact (restart parameter remaining stack word).trans (zero_parameter parameter remaining stack word)

end NFCS149.RegisterCompare
