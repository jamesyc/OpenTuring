module

public import NFCS149.RowExecution
public import NFCS149.RegisterMode
public import NFCS149.ColdStack

/-! Native cold normalization through the first read of the missing W register.
The program is cut on every selection of W, and the proof holds for every
ghost value in that coordinate. It therefore makes no claim that an absent
unary block already represents an ordinary zero register.
-/
@[expose] public section
namespace NFCS149.NativeStartup
open OpenTuring OpenTuring.RegisterMachine OpenTuring.RegisterMachine.Macros
open OpenTuring.Encoding.Pairing
open NFCS149.RegisterProgram NFCS149.RegisterMacros

/-- The first retained generated value is held in C before installation. -/
def cacheAtFirstWord : Nat := (Commands.rows.generate 30 0 9).headD 0

private theorem generated_nonempty : Commands.rows.generate 30 0 9 ≠ [] := by
  intro empty
  have length := Commands.generated_list_length 30 0 9
  rw [empty] at length
  contradiction

private theorem generated_stack :
    Cantor.pack (Commands.rows.generate 30 0 9) (Cantor.pair (Calculus.H 30) 49) =
      Cantor.pair cacheAtFirstWord (Cantor.pack ColdStack.beforeBorrow 49) := by
  unfold cacheAtFirstWord ColdStack.beforeBorrow
  rw [Cantor.pack_append]
  cases shape : Commands.rows.generate 30 0 9 with
  | nil => exact (generated_nonempty shape).elim
  | cons head tail => rfl

/-- Full symbolic native execution from the cold entry to the first W issue.
No step in the witness can select W: such an operation is a halt in the cut
program. The astronomical stack values are never evaluated as finite literals. -/
theorem cold_to_first_word (ghost : Nat) :
    Walk beforeWordProgram ⟨label 2011, bank 0 0 9 0 30 0 49 ghost⟩
      ⟨label 8, bank 0 0 0 0 cacheAtFirstWord 0 (Cantor.pack ColdStack.beforeBorrow 49) ghost⟩ := by
  have generated := RowExecution.cold_entry_generation 9 30 49 ghost
  have computedCache : 30 + 9 + 1 = 40 := rfl
  rw [computedCache, generated_stack] at generated
  refine generated.trans ?_
  apply RegisterMode.cold_compare_pop
  · have above := Calculus.cantorian_above_cache 0 0 40
    have bounded := Cantor.right_le 0 (Calculus.value .cantorian 0 0 40)
    omega
  · exact ColdStack.beforeBorrow_positive

/-- The virtual value one supports the partial seven-register tape frame. -/
theorem cold_to_first_word_ghost_one :
    Walk beforeWordProgram ⟨coldEntry, bank 0 0 9 0 30 0 49 1⟩
      ⟨label 8, bank 0 0 0 0 cacheAtFirstWord 0 (Cantor.pack ColdStack.beforeBorrow 49) 1⟩ := by
  rw [MacroCertificate.coldEntry_eq]
  exact cold_to_first_word 1

/-- The endpoint is exactly where the guard cuts the program. -/
theorem first_word_is_cut : beforeWordProgram (label 8) = .halt := by decide +kernel

end NFCS149.NativeStartup
