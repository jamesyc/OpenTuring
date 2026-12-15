module
public import OpenTuring.FirstOrder.FiniteSymbolTable
public import Foundation.FirstOrder.Syntax.Classical.PrimrecCoding

/-! Uniform primitive recursive coding for languages given by finite symbol
tables. The only effective hypothesis is the number of symbols at each arity. -/
@[expose] public section
namespace OpenTuring.FirstOrder
open FFL FFL.FirstOrder

/-- The validity of a numeric table index is uniform in the arity. -/
theorem FiniteSymbolTable.roundtrip_primrec {Symbol : Nat → Type u}
    [∀ k, DecidableEq (Symbol k)] (table : FiniteSymbolTable Symbol)
    (length_primrec : Primrec fun k => (table.symbols k).length) :
    Primrec₂ fun k n =>
      letI : Encodable (Symbol k) := table.encoding k
      Encodable.encode (Encodable.decode n : Option (Symbol k)) := by
  have h : Primrec fun p : Nat × Nat =>
      if p.2 < (table.symbols p.1).length then p.2 + 1 else 0 := by
    have length : Primrec fun p : Nat × Nat => (table.symbols p.1).length :=
      length_primrec.comp Primrec.fst
    primrec
  refine h.of_eq ?_
  rintro ⟨k,n⟩
  exact (listCoding_roundtrip (table.symbols k) (table.distinct k)
    table.complete n).symm

/-- Add the uniform decoding interface required by the existing term and formula
coders, without changing either finite table's canonical encoding. -/
theorem FiniteSymbolTable.languagePrimcodable {L : Language} [L.DecidableEq]
    (functions : FiniteSymbolTable L.Func) (relations : FiniteSymbolTable L.Rel)
    (functions_primrec : Primrec fun k => (functions.symbols k).length)
    (relations_primrec : Primrec fun k => (relations.symbols k).length) :
    letI : L.Encodable := ⟨functions.encoding, relations.encoding⟩
    L.Primcodable := by
  let : L.Encodable := ⟨functions.encoding, relations.encoding⟩
  exact ⟨functions.roundtrip_primrec functions_primrec,
    relations.roundtrip_primrec relations_primrec⟩

end OpenTuring.FirstOrder
