module
public import OpenTuring.Theory.NFU.Foundation.Syntax
public import OpenTuring.FirstOrder.FiniteSymbolTable

/-! Fixed finite symbol tables for the NFU proof signature. -/
@[expose] public section
namespace OpenTuring.Theory.NFU.Foundation
open FFL FFL.FirstOrder
open OpenTuring.FirstOrder (FiniteSymbolTable)

def functionTable : FiniteSymbolTable (fun _ => Empty) where
  symbols _ := []
  complete symbol := Empty.elim symbol
  distinct _ := List.nodup_nil

def relations : (arity : Nat) → List (RelationSymbol arity)
  | 0 => []
  | 1 => [.set]
  | 2 => [.equal,.member]
  | _+3 => []

def relationTable : FiniteSymbolTable RelationSymbol where
  symbols := relations
  complete symbol := by cases symbol <;> simp [relations]
  distinct arity := by
    cases arity with
    | zero => decide
    | succ arity =>
      cases arity with
      | zero => decide
      | succ arity => cases arity <;> simp [relations]

instance : language.DecidableEq where
  func _ := inferInstanceAs (DecidableEq Empty)
  rel arity := inferInstanceAs (DecidableEq (RelationSymbol arity))

instance : language.Encodable where
  func arity := functionTable.encoding arity
  rel arity := relationTable.encoding arity

instance : language.Finite where
  func := functionTable.fintype 0 (by intro _ symbol; exact Empty.elim symbol)
  rel := relationTable.fintype 3 (by intro _ symbol; cases symbol <;> decide)

end OpenTuring.Theory.NFU.Foundation
