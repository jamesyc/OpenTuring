module
public import OpenTuring.Theory.NF.FiniteAxioms.Syntax
public import OpenTuring.FirstOrder.FiniteSymbolTable

/-! Finite symbol tables for the NF presentation, independently of arithmetic
proof coding. The two predicates are ordinary relation symbols. -/
@[expose] public section
namespace OpenTuring.Theory.NF.FiniteAxioms
open FFL FFL.FirstOrder
open OpenTuring.FirstOrder (FiniteSymbolTable)

def functions : (arity : Nat) → List (FunctionSymbol arity)
  | 0 => [.zero]
  | 1 => []
  | 2 => (List.finRange 32).map FunctionSymbol.binary
  | _+3 => []

def relations : (arity : Nat) → List (RelationSymbol arity)
  | 0 => []
  | 1 => []
  | 2 => [.equal,.member]
  | _+3 => []

theorem functions_complete {arity : Nat} (symbol : FunctionSymbol arity) :
    symbol ∈ functions arity := by
  cases symbol with
  | zero => simp [functions]
  | binary i => exact List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩

theorem relations_complete {arity : Nat} (symbol : RelationSymbol arity) :
    symbol ∈ relations arity := by cases symbol <;> simp [relations]

theorem functions_distinct (arity : Nat) : (functions arity).Nodup := by
  cases arity with
  | zero => decide
  | succ arity =>
    cases arity with
    | zero => decide
    | succ arity =>
      cases arity with
      | zero => decide
      | succ arity => simp [functions]

theorem relations_distinct (arity : Nat) : (relations arity).Nodup := by
  cases arity with
  | zero => decide
  | succ arity =>
    cases arity with
    | zero => decide
    | succ arity => cases arity <;> simp [relations]

instance : language.DecidableEq where
  func arity := inferInstanceAs (DecidableEq (FunctionSymbol arity))
  rel arity := inferInstanceAs (DecidableEq (RelationSymbol arity))

def functionTable : FiniteSymbolTable FunctionSymbol where
  symbols := functions
  complete := functions_complete
  distinct := functions_distinct

def relationTable : FiniteSymbolTable RelationSymbol where
  symbols := relations
  complete := relations_complete
  distinct := relations_distinct

instance : language.Finite where
  func := functionTable.fintype 3 (by intro _ symbol; cases symbol <;> decide)
  rel := relationTable.fintype 3 (by intro _ symbol; cases symbol <;> decide)

instance (arity : Nat) : Encodable (FunctionSymbol arity) := functionTable.encoding arity

instance (arity : Nat) : Encodable (RelationSymbol arity) := relationTable.encoding arity

instance : language.Encodable where
  func arity := functionTable.encoding arity
  rel arity := relationTable.encoding arity

end OpenTuring.Theory.NF.FiniteAxioms
