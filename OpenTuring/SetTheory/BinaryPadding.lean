module
public import OpenTuring.Machine.Binary.Terminal.Padding
public import OpenTuring.Logic.BinaryHaltingFormula

@[expose] public section
namespace OpenTuring.SetTheory.Arithmetic
open OpenTuring.Machine.Binary.Terminal
open OpenTuring.Logic.Membership UncheckedSetFormula
variable {m n : Nat} {V : Type u}

theorem history_pad (M : TM m) (size : m ≤ n) (E : V → V → Prop) :
    HaltingHistory E (BinaryStep E Fin.val M.partialTable) (BlankStart E 0)
      (MissingBinaryRow E Fin.val M.partialTable) →
    HaltingHistory E (BinaryStep E Fin.val (M.pad size).partialTable) (BlankStart E 0)
      (MissingBinaryRow E Fin.val (M.pad size).partialTable) :=
  history_of_table_map E (Fin.castLE size) (fun _ => rfl) (M.pad_partialTable size)

theorem eval_finBinaryHalting_pad [NeZero m] [NeZero n] (M : TM m) (size : m ≤ n)
    (E : V → V → Prop) (s : Nat → V)
    (h : eval E (finBinaryHalting M.partialTable 0) s) :
    eval E (finBinaryHalting (M.pad size).partialTable 0) s :=
  (eval_finBinaryHalting (M.pad size).partialTable 0 E s).mpr
    (history_pad M size E ((eval_finBinaryHalting M.partialTable 0 E s).mp h))

end OpenTuring.SetTheory.Arithmetic
