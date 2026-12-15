module

public import NFCS149.ModelRegisterMacros
public import NFCS149.MacroCertificate
public import OpenTuring.Calculus.BinaryImplication.Model

/-! MODE comparison for every element of every PA model.
The two backwards branches are proved terminating by definable PA induction;
the input cache and comparison operands need not be standard numerals.
-/

@[expose] public section
namespace NFCS149.ModelCompare

open _root_.FirstOrder _root_.FirstOrder.Language
open OpenTuring OpenTuring.FirstOrder OpenTuring.Arithmetic.Model
open OpenTuring.RegisterMachine OpenTuring.RegisterMachine.ModelMacros
open NFCS149.RegisterProgram NFCS149.ModelRegisterMacros
open NFCS149.RegisterMacros (label)

variable {A : Type} [L_arith.Structure A]
local notation "𝟘" => zeroA A
local notation "S" => succA A
local infixl:65 " +ₐ " => addA A

/-- The odd implication constructor tested by MODE. -/
noncomputable abbrev implication (top parameter : A) : A :=
  OpenTuring.Calculus.BinaryImplication.Model.imp top parameter

variable (hPA : A ⊨ PA)
include hPA

private theorem prepare (top parameter cache stack word : A) :
    Continuation program ⟨label 1909, bank 𝟘 top 𝟘 parameter cache 𝟘 stack word⟩
      ⟨label 1944, bank 𝟘 (doubledPair parameter top) 𝟘 parameter cache 𝟘 stack word⟩ :=
  (push_b hPA MacroCertificate.push_1909 top 𝟘 parameter cache stack word).trans hPA
    (star hPA MacroCertificate.star_1925 parameter 𝟘 parameter cache top stack word)

theorem compare_prefix (cache excess rank parameter stack word : A) :
    Continuation program ⟨label 1944, bank 𝟘 (cache +ₐ excess) rank parameter cache 𝟘 stack word⟩
      ⟨label 1946, bank 𝟘 excess rank parameter 𝟘 𝟘 stack word⟩ := by
  have defined : Definable1 A (fun cache =>
      Continuation program ⟨label 1944, bank 𝟘 (cache +ₐ excess) rank parameter cache 𝟘 stack word⟩
        ⟨label 1946, bank 𝟘 excess rank parameter 𝟘 𝟘 stack word⟩) :=
    Continuation.defined hPA _ _ _ _
      (bank_defined (.const _) (definable_add.app₂ (.proj 0) (.const excess))
        (.const rank) (.const parameter) (.proj 0) (.const _) (.const stack) (.const word))
      (fun r => .const _)
  refine Definable1.induction hPA defined ?_ ?_ cache
  · simpa only [pa_zero_add hPA] using
      Continuation.zero hPA MacroCertificate.instruction_1944
        (bank 𝟘 excess rank parameter 𝟘 𝟘 stack word) rfl
  · intro cache ih
    refine (Continuation.dec hPA MacroCertificate.instruction_1944 _ cache rfl).trans hPA ?_
    rw [set_C]
    refine (Continuation.dec hPA MacroCertificate.instruction_1943 _ (cache +ₐ excess) ?_).trans hPA ?_
    · exact pa_succ_add hPA _ _
    · rw [set_T]
      exact ih

private theorem overflow (top remaining parameter stack word : A) :
    Continuation program ⟨label 1944, bank 𝟘 top 𝟘 parameter (S (top +ₐ remaining)) 𝟘 stack word⟩
      ⟨label 1951, bank 𝟘 𝟘 𝟘 parameter remaining 𝟘 stack word⟩ := by
  have defined : Definable1 A (fun top =>
      Continuation program ⟨label 1944, bank 𝟘 top 𝟘 parameter (S (top +ₐ remaining)) 𝟘 stack word⟩
        ⟨label 1951, bank 𝟘 𝟘 𝟘 parameter remaining 𝟘 stack word⟩) :=
    Continuation.defined hPA _ _ _ _
      (bank_defined (.const _) (.proj 0) (.const _) (.const parameter)
        (FiniteDefinableFunction.comp definable_succ
          (definable_add.app₂ (.proj 0) (.const remaining)))
        (.const _) (.const stack) (.const word))
      (fun r => .const _)
  refine Definable1.induction hPA defined ?_ ?_ top
  · simp only [pa_zero_add hPA]
    refine (Continuation.dec hPA MacroCertificate.instruction_1944 _ remaining rfl).trans hPA ?_
    rw [set_C]
    exact Continuation.zero hPA MacroCertificate.instruction_1943 _ rfl
  · intro top ih
    refine (Continuation.dec hPA MacroCertificate.instruction_1944 _ (S (top +ₐ remaining)) ?_).trans hPA ?_
    · change S ((S top) +ₐ remaining) = S (S (top +ₐ remaining))
      rw [pa_succ_add hPA]
    · rw [set_C]
      refine (Continuation.dec hPA MacroCertificate.instruction_1943 _ top rfl).trans hPA ?_
      rw [set_T]
      exact ih

private theorem zero_exit (stack word : A) :
    Continuation program ⟨label 1951, bank 𝟘 𝟘 𝟘 𝟘 𝟘 𝟘 stack word⟩
      ⟨label 1978, bank 𝟘 𝟘 𝟘 𝟘 𝟘 𝟘 stack word⟩ :=
  (Continuation.zero hPA MacroCertificate.instruction_1951 _ rfl).trans hPA
    ((Continuation.zero hPA MacroCertificate.instruction_1949 _ rfl).trans hPA
      ((Continuation.zero hPA MacroCertificate.instruction_1971 _ rfl).trans hPA
        (Continuation.zero hPA MacroCertificate.instruction_1977 _ rfl)))

private theorem drain_top (top stack word : A) :
    Continuation program ⟨label 1948, bank 𝟘 top 𝟘 𝟘 𝟘 𝟘 stack word⟩
      ⟨label 1951, bank 𝟘 𝟘 𝟘 𝟘 𝟘 𝟘 stack word⟩ := by
  have defined : Definable1 A (fun top =>
      Continuation program ⟨label 1948, bank 𝟘 top 𝟘 𝟘 𝟘 𝟘 stack word⟩
        ⟨label 1951, bank 𝟘 𝟘 𝟘 𝟘 𝟘 𝟘 stack word⟩) :=
    Continuation.defined hPA _ _ _ _
      (bank_defined (.const _) (.proj 0) (.const _) (.const _) (.const _)
        (.const _) (.const stack) (.const word)) (fun r => .const _)
  refine Definable1.induction hPA defined ?_ ?_ top
  · exact Continuation.zero hPA MacroCertificate.instruction_1948 _ rfl
  · intro top ih
    refine (Continuation.dec hPA MacroCertificate.instruction_1948 _ top rfl).trans hPA ?_
    rw [set_T]
    exact (Continuation.zero hPA MacroCertificate.instruction_1944 _ rfl).trans hPA
      ((Continuation.zero hPA MacroCertificate.instruction_1946 _ rfl).trans hPA ih)

private theorem finish_low (top parameter stack word : A) :
    Continuation program ⟨label 1946, bank 𝟘 top 𝟘 parameter 𝟘 𝟘 stack word⟩
      ⟨label 1978, bank 𝟘 𝟘 𝟘 𝟘 𝟘 𝟘 stack word⟩ := by
  have view : TwoView (fun b t => bank 𝟘 t 𝟘 b 𝟘 𝟘 stack word) 3 1 := by
    constructor <;> intros <;> first | rfl | simp only [set_B, set_T]
  refine (ModelMacros.double hPA MacroCertificate.instruction_1946 MacroCertificate.instruction_1947
    MacroCertificate.instruction_4000 _ view parameter top).trans hPA ?_
  exact (drain_top hPA _ stack word).trans hPA (zero_exit hPA stack word)

private theorem parameter_to_top (parameter cache stack word : A) :
    Continuation program ⟨label 1951, bank 𝟘 𝟘 𝟘 parameter cache 𝟘 stack word⟩
      ⟨label 1949, bank 𝟘 parameter 𝟘 𝟘 cache 𝟘 stack word⟩ := by
  have view : TwoView (fun b t => bank 𝟘 t 𝟘 b cache 𝟘 stack word) 3 1 := by
    constructor <;> intros <;> first | rfl | simp only [set_B, set_T]
  simpa only [pa_zero_add hPA] using ModelMacros.move hPA MacroCertificate.instruction_1951
    MacroCertificate.instruction_1952 _ view parameter 𝟘

private theorem finish_equal (parameter stack word : A) :
    Continuation program ⟨label 1951, bank 𝟘 𝟘 𝟘 parameter 𝟘 𝟘 stack word⟩
      ⟨label 1978, bank 𝟘 parameter 𝟘 𝟘 𝟘 𝟘 stack word⟩ :=
  (parameter_to_top hPA parameter 𝟘 stack word).trans hPA
    ((Continuation.zero hPA MacroCertificate.instruction_1949 _ rfl).trans hPA
      ((Continuation.zero hPA MacroCertificate.instruction_1971 _ rfl).trans hPA
        (Continuation.zero hPA MacroCertificate.instruction_1977 _ rfl)))

private theorem restart (parameter cache stack word : A) :
    Continuation program ⟨label 1951, bank 𝟘 𝟘 𝟘 parameter (S cache) 𝟘 stack word⟩
      ⟨label 1909, bank 𝟘 parameter 𝟘 𝟘 cache 𝟘 stack word⟩ := by
  refine (parameter_to_top hPA parameter (S cache) stack word).trans hPA ?_
  refine (Continuation.dec hPA MacroCertificate.instruction_1949 _ cache rfl).trans hPA ?_
  rw [set_C]
  exact Continuation.zero hPA MacroCertificate.instruction_29 _ rfl

private theorem zero_prepare (cache stack word : A) :
    Continuation program ⟨label 1909, bank 𝟘 𝟘 𝟘 𝟘 cache 𝟘 stack word⟩
      ⟨label 1944, bank 𝟘 𝟘 𝟘 𝟘 cache 𝟘 stack word⟩ := by
  simpa only [doubledPair, pa_pairC_zero hPA, pa_zero_add hPA] using
    prepare hPA 𝟘 𝟘 cache stack word

private theorem zero_mode_clear (cache stack word : A) :
    Continuation program ⟨label 1944, bank 𝟘 𝟘 𝟘 𝟘 cache 𝟘 stack word⟩
      ⟨label 1978, bank 𝟘 𝟘 𝟘 𝟘 𝟘 𝟘 stack word⟩ := by
  have defined : Definable1 A (fun cache =>
      Continuation program ⟨label 1944, bank 𝟘 𝟘 𝟘 𝟘 cache 𝟘 stack word⟩
        ⟨label 1978, bank 𝟘 𝟘 𝟘 𝟘 𝟘 𝟘 stack word⟩) :=
    Continuation.defined hPA _ _ _ _
      (bank_defined (.const _) (.const _) (.const _) (.const _) (.proj 0)
        (.const _) (.const stack) (.const word)) (fun r => .const _)
  refine pa_strong_induction hPA
    (P := fun cache => Continuation program
      ⟨label 1944, bank 𝟘 𝟘 𝟘 𝟘 cache 𝟘 stack word⟩
      ⟨label 1978, bank 𝟘 𝟘 𝟘 𝟘 𝟘 𝟘 stack word⟩) defined ?_ cache
  intro cache ih
  rcases pa_cases hPA cache with rfl | ⟨cache, rfl⟩
  · exact (Continuation.zero hPA MacroCertificate.instruction_1944 _ rfl).trans hPA
      (finish_low hPA 𝟘 𝟘 stack word)
  · refine (Continuation.dec hPA MacroCertificate.instruction_1944 _ cache rfl).trans hPA ?_
    rw [set_C]
    refine (Continuation.zero hPA MacroCertificate.instruction_1943 _ rfl).trans hPA ?_
    rcases pa_cases hPA cache with rfl | ⟨cache, rfl⟩
    · exact zero_exit hPA stack word
    · refine (restart hPA 𝟘 cache stack word).trans hPA ?_
      refine (zero_prepare hPA cache stack word).trans hPA ?_
      apply ih cache
      exact ⟨ofNatA A 1, by
        simp only [pa_ofNat_succ, pa_ofNat_zero, (basicLaws_of_model hPA).add_succ,
          (basicLaws_of_model hPA).add_zero]⟩

private theorem excess_of_not_le {small big : A} (notLow : ¬ leA A big small) :
    ∃ remaining, big = S (small +ₐ remaining) := by
  have high : leA A small big := (pa_le_total hPA small big).resolve_right notLow
  obtain ⟨difference, sum⟩ := high
  rcases pa_cases hPA difference with rfl | ⟨remaining, rfl⟩
  · rw [(basicLaws_of_model hPA).add_zero] at sum
    subst big
    exact (notLow (pa_le_refl hPA small)).elim
  · exact ⟨remaining, by rw [← sum, (basicLaws_of_model hPA).add_succ]⟩

theorem zero_parameter (top cache stack word : A) :
    Continuation program ⟨label 1909, bank 𝟘 top 𝟘 𝟘 cache 𝟘 stack word⟩
      ⟨label 1978, bank 𝟘 𝟘 𝟘 𝟘 𝟘 𝟘 stack word⟩ := by
  refine (prepare hPA top 𝟘 cache stack word).trans hPA ?_
  by_cases low : leA A cache (doubledPair 𝟘 top)
  · obtain ⟨excess, shape⟩ := low
    rw [← shape]
    exact (compare_prefix hPA cache excess 𝟘 𝟘 stack word).trans hPA
      (finish_low hPA excess 𝟘 stack word)
  · obtain ⟨remaining, shape⟩ := excess_of_not_le hPA low
    rw [shape]
    refine (overflow hPA _ remaining 𝟘 stack word).trans hPA ?_
    rcases pa_cases hPA remaining with rfl | ⟨remaining, rfl⟩
    · exact finish_equal hPA 𝟘 stack word
    · exact (restart hPA 𝟘 remaining stack word).trans hPA
        ((zero_prepare hPA remaining stack word).trans hPA
          (zero_mode_clear hPA remaining stack word))

open Classical in
/-- MODE returns the parameter precisely when the incoming cache is its
implication code, clears B and C, and has an actual internally coded run. -/
theorem compare (top parameter cache stack word : A) :
    Continuation program ⟨label 1909, bank 𝟘 top 𝟘 parameter cache 𝟘 stack word⟩
      ⟨label 1978, bank 𝟘 (if cache = implication top parameter then parameter else 𝟘)
        𝟘 𝟘 𝟘 𝟘 stack word⟩ := by
  refine (prepare hPA top parameter cache stack word).trans hPA ?_
  by_cases low : leA A cache (doubledPair parameter top)
  · have mismatch : cache ≠ implication top parameter := by
      intro same
      change cache = S (doubledPair parameter top) at same
      rw [same] at low
      exact pa_lt_irrefl hPA _ (pa_lt_of_lt_of_le hPA
        ((pa_lt_succ_iff_le hPA).mpr (pa_le_refl hPA _)) low)
    rw [ite_eq_right mismatch]
    obtain ⟨excess, shape⟩ := low
    rw [← shape]
    exact (compare_prefix hPA cache excess 𝟘 parameter stack word).trans hPA
      (finish_low hPA excess parameter stack word)
  · obtain ⟨remaining, shape⟩ := excess_of_not_le hPA low
    rw [shape]
    refine (overflow hPA _ remaining parameter stack word).trans hPA ?_
    rcases pa_cases hPA remaining with rfl | ⟨remaining, rfl⟩
    · have equal : S (doubledPair parameter top +ₐ 𝟘) = implication top parameter := by
        rw [(basicLaws_of_model hPA).add_zero]
        rfl
      rw [ite_eq_left equal]
      exact finish_equal hPA parameter stack word
    · have mismatch : S (doubledPair parameter top +ₐ S remaining) ≠ implication top parameter := by
        intro same
        have addition := (basicLaws_of_model hPA).succ_inj same
        have nonzero : S remaining = 𝟘 := pa_add_left_cancel hPA
          (addition.trans ((basicLaws_of_model hPA).add_zero _).symm)
        exact (basicLaws_of_model hPA).succ_ne_zero remaining nonzero
      rw [ite_eq_right mismatch]
      exact (restart hPA parameter remaining stack word).trans hPA
        (zero_parameter hPA parameter remaining stack word)

end NFCS149.ModelCompare
