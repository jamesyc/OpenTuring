module
public import OpenTuring.Theory.NFU.Foundation.Symbols
public import OpenTuring.FirstOrder.FiniteSymbolTable.Primrec

/-! Uniform primitive recursive term and formula coding for the NFU
signature, using the shared finite-symbol-table construction. -/
@[expose] public section
namespace OpenTuring.Theory.NFU.Foundation
open FFL FFL.FirstOrder
open OpenTuring.FirstOrder (FiniteSymbolTable)

theorem functions_length_primrec : Primrec fun k => (functionTable.symbols k).length :=
  Primrec.const 0

theorem relations_length_primrec : Primrec fun k => (relations k).length := by
  have recognized : Primrec fun k : Nat => if k = 1 then 1 else if k = 2 then 2 else 0 := by
    primrec
  refine recognized.of_eq ?_
  intro k
  cases k with
  | zero => rfl
  | succ k =>
    cases k with
    | zero => rfl
    | succ k => cases k <;> simp [relations]

instance : language.Primcodable :=
  FiniteSymbolTable.languagePrimcodable (L := language) functionTable relationTable
    functions_length_primrec relations_length_primrec

end OpenTuring.Theory.NFU.Foundation
