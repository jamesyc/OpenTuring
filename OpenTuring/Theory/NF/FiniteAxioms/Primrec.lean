module
public import OpenTuring.Theory.NF.FiniteAxioms.Symbols
public import OpenTuring.FirstOrder.FiniteSymbolTable.Primrec

/-! Primitive recursive syntax coding for the literal finite NF presentation. -/
@[expose] public section
namespace OpenTuring.Theory.NF.FiniteAxioms
open FFL FFL.FirstOrder
open OpenTuring.FirstOrder (FiniteSymbolTable)

theorem functions_length_primrec : Primrec fun k => (functions k).length := by
  have h : Primrec fun k : Nat => if k = 0 then 1 else if k = 2 then 32 else 0 := by
    primrec
  refine h.of_eq ?_
  intro k
  cases k with
  | zero => rfl
  | succ k =>
    cases k with
    | zero => rfl
    | succ k => cases k <;> simp [functions]

theorem relations_length_primrec : Primrec fun k => (relations k).length := by
  have h : Primrec fun k : Nat => if k = 2 then 2 else 0 := by primrec
  refine h.of_eq ?_
  intro k
  cases k with
  | zero => rfl
  | succ k => cases k with
    | zero => rfl
    | succ k => cases k <;> simp [relations]

instance : language.Primcodable :=
  FiniteSymbolTable.languagePrimcodable (L := language) functionTable relationTable
    functions_length_primrec relations_length_primrec

end OpenTuring.Theory.NF.FiniteAxioms
