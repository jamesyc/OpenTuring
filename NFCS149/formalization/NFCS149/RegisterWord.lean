module
public import NFCS149.RegisterMode
public import OpenTuring.Encoding.Pairing.Cantor.Stack

/-! Native command-field decoding, safe zero-word drains, and refill.
These contracts use complete eight-register files after W installation
and are unbounded in every arithmetic argument. -/
@[expose] public section
namespace NFCS149.RegisterWord
open OpenTuring OpenTuring.RegisterMachine OpenTuring.RegisterMachine.Macros
open OpenTuring.Encoding.Pairing
open NFCS149.RegisterProgram NFCS149.RegisterMacros

theorem first_field (top r b cache stack word : Nat) :
    Walk program ⟨label 8, bank 0 top r b cache 0 stack word⟩
      ⟨label 18, bank 0 top (r + (Cantor.unpair word).1) b cache 0 stack (Cantor.unpair word).2⟩ := by
  refine (unpair_word MacroCertificate.unpair_8 top r b cache stack word).trans ?_
  have view : TwoView (fun l r => bank 0 top r b cache l stack (Cantor.unpair word).2) 5 2 := by
    constructor <;> intros <;> first | rfl | simp only [set_L, set_R]
  exact Macros.move MacroCertificate.move_16.1 MacroCertificate.move_16.2 _ view _ r

theorem second_field (top r b cache stack word : Nat) :
    Walk program ⟨label 18, bank 0 top r b cache 0 stack word⟩
      ⟨label 28, bank 0 top r (b + (Cantor.unpair word).1) cache 0 stack (Cantor.unpair word).2⟩ := by
  refine (unpair_word MacroCertificate.unpair_18 top r b cache stack word).trans ?_
  have view : TwoView (fun l b => bank 0 top r b cache l stack (Cantor.unpair word).2) 5 3 := by
    constructor <;> intros <;> first | rfl | simp only [set_L, set_B]
  exact Macros.move MacroCertificate.move_26.1 MacroCertificate.move_26.2 _ view _ b

/-- Exceptional installation returns at the positive successor of the first
W test. The new zero W consequently produces tag one. -/
theorem installed_fields (cache stack : Nat) :
    Walk program ⟨label 9, bank 0 0 0 0 cache 0 stack 0⟩
      ⟨label 1909, bank 0 0 0 0 cache 0 stack 0⟩ := by
  refine (Walk.zero MacroCertificate.instruction_9 _ rfl).trans ?_
  refine (Walk.zero MacroCertificate.instruction_11 _ rfl).trans ?_
  refine (Walk.inc MacroCertificate.instruction_13 _).trans ?_
  have getL : bank 0 0 0 0 cache 0 stack 0 5 = 0 := rfl
  rw [getL, set_L]
  refine (Walk.zero MacroCertificate.instruction_8 _ rfl).trans ?_
  refine (Walk.zero MacroCertificate.instruction_14 _ rfl).trans ?_
  refine (Walk.dec MacroCertificate.instruction_16 _ 0 rfl).trans ?_
  rw [set_L]
  refine (Walk.inc MacroCertificate.instruction_17 _).trans ?_
  have getR : bank 0 0 0 0 cache 0 stack 0 2 = 0 := rfl
  rw [getR, set_R]
  refine (Walk.zero MacroCertificate.instruction_16 _ rfl).trans ?_
  refine (second_field 0 1 0 cache stack 0).trans ?_
  refine (Walk.dec MacroCertificate.instruction_28 _ 0 rfl).trans ?_
  rw [set_R]
  exact Walk.zero MacroCertificate.instruction_29 _ rfl

/-- Every cache other than two passes the alarm and is cleared. -/
theorem safe_alarm (top r b cache stack word : Nat) (safe : cache ≠ 2) :
    Walk program ⟨label 1971, bank 0 top r b cache 0 stack word⟩
      ⟨label 1978, bank 0 top r b 0 0 stack word⟩ := by
  have clearCache (n : Nat) :
      Walk program ⟨label 1977, bank 0 top r b n 0 stack word⟩
        ⟨label 1978, bank 0 top r b 0 0 stack word⟩ :=
    Macros.clear MacroCertificate.instruction_1977 (fun c => bank 0 top r b c 0 stack word)
      (fun _ => rfl) (fun _ _ => set_C ..) n
  cases cache with
  | zero => exact (Walk.zero MacroCertificate.instruction_1971 _ rfl).trans (clearCache 0)
  | succ cache =>
      refine (Walk.dec MacroCertificate.instruction_1971 _ cache rfl).trans ?_
      rw [set_C]
      cases cache with
      | zero => exact (Walk.zero MacroCertificate.instruction_1972 _ rfl).trans (clearCache 0)
      | succ cache =>
          refine (Walk.dec MacroCertificate.instruction_1972 _ cache rfl).trans ?_
          rw [set_C]
          cases cache with
          | zero => exact (safe rfl).elim
          | succ cache =>
              refine (Walk.dec MacroCertificate.instruction_1973 _ cache rfl).trans ?_
              rw [set_C]
              exact clearCache cache

/-- A zero command observes the old cache and pops once, stopping before the
next stack test. The newly exposed cache has not yet been observed. -/
theorem zero_pop (top parameter cache head tail : Nat) (safe : cache ≠ 2) :
    Walk program ⟨label 8, bank 0 top 0 parameter cache 0 (Cantor.pair head tail) 0⟩
      ⟨label 0, bank 0 top 0 parameter head 0 tail 0⟩ := by
  refine (first_field top 0 parameter cache (Cantor.pair head tail) 0).trans ?_
  refine (second_field top 0 parameter cache (Cantor.pair head tail) 0).trans ?_
  refine (Walk.zero MacroCertificate.instruction_28 _ rfl).trans ?_
  refine (safe_alarm top 0 parameter cache (Cantor.pair head tail) 0 safe).trans ?_
  exact RegisterMode.original (RegisterMode.pop_cache top 0 parameter head tail 0)

/-- Values awaiting observation, followed by an unobserved positive bottom. -/
def drainStart (top parameter : Nat) (front : List Nat) (bottom : Nat) : State Register Label :=
  match front with
  | [] => ⟨label 0, bank 0 top 0 parameter bottom 0 0 0⟩
  | head :: tail => ⟨label 8, bank 0 top 0 parameter head 0 (Cantor.pack tail (Cantor.pair bottom 0)) 0⟩

theorem drain (top parameter bottom : Nat) (front : List Nat) (positive : 0 < bottom)
    (safe : ∀ x ∈ front, x ≠ 2) :
    Walk program (drainStart top parameter front bottom)
      ⟨label 0, bank 0 top 0 parameter bottom 0 0 0⟩ := by
  induction front with
  | nil => exact Walk.refl _
  | cons head tail ih =>
      have headSafe := safe head List.mem_cons_self
      have tailSafe : ∀ x ∈ tail, x ≠ 2 := fun x member => safe x (List.mem_cons_of_mem head member)
      cases tail with
      | nil => exact zero_pop top parameter head bottom 0 headSafe
      | cons next tail =>
          refine (zero_pop top parameter head next (Cantor.pack tail (Cantor.pair bottom 0)) headSafe).trans ?_
          have remaining : 0 < Cantor.pack tail (Cantor.pair bottom 0) :=
            Cantor.pack_pos tail (Cantor.positive_left positive 0)
          refine (RegisterMode.original (RegisterMode.resume_positive top 0 parameter next
            (Cantor.pack tail (Cantor.pair bottom 0)) 0 remaining)).trans ?_
          exact ih tailSafe

/-- The refill loop adds the drained cache to W while counting its successor
in T and preserving the remaining register values. -/
theorem refill_loop (cache top r b word : Nat) :
    Walk program ⟨label 3, bank 0 top r b cache 0 0 word⟩
      ⟨label 10001, bank 0 (top + cache + 1) r b 0 0 0 (word + cache)⟩ := by
  induction cache generalizing top word with
  | zero =>
      refine (Walk.inc MacroCertificate.instruction_3 _).trans ?_
      have getT : bank 0 top r b 0 0 0 word 1 = top := rfl
      rw [getT, set_T]
      simpa only [Nat.add_zero] using Walk.zero MacroCertificate.instruction_4
        (bank 0 (top + 1) r b 0 0 0 word) rfl
  | succ cache ih =>
      refine (Walk.inc MacroCertificate.instruction_3 _).trans ?_
      have getT : bank 0 top r b (cache + 1) 0 0 word 1 = top := rfl
      rw [getT, set_T]
      refine (Walk.dec MacroCertificate.instruction_4 _ cache rfl).trans ?_
      rw [set_C]
      refine (Walk.inc MacroCertificate.instruction_5 _).trans ?_
      have getW : bank 0 (top + 1) r b cache 0 0 word 7 = word := rfl
      rw [getW, set_W]
      have topEq : top + 1 + cache + 1 = top + (cache + 1) + 1 := by omega
      have wordEq : word + 1 + cache = word + (cache + 1) := by omega
      simpa only [topEq, wordEq] using ih (top + 1) (word + 1)

/-- Exact numerical refill for an arbitrary remaining command stream. -/
theorem refill (top r b cache word : Nat) :
    Walk program ⟨label 0, bank 0 top r b cache 0 0 word⟩
      ⟨label 8, bank 0 0 r b 0 0 (Cantor.pair (cache + 1) 0) (word + cache)⟩ := by
  refine (Walk.zero MacroCertificate.instruction_0 _ rfl).trans ?_
  refine (Macros.clear MacroCertificate.instruction_2 (fun t => bank 0 t r b cache 0 0 word)
    (fun _ => rfl) (fun _ _ => set_T ..) top).trans ?_
  refine (refill_loop cache 0 r b word).trans ?_
  simpa only [Nat.zero_add] using pair_stack MacroCertificate.pair_10001 (cache + 1) r b 0 0 0 (word + cache)

end NFCS149.RegisterWord
