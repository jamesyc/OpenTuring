module
public import OpenTuring.Calculus.Applicative.FirstOrder.Syntax
public import OpenTuring.FirstOrder.FiniteSymbolTable.Arithmetic
public import Foundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.Theory

/-! Effective finite symbol tables and literal axiom recognizers for the
independent core and readback theories. -/
@[expose] public section
namespace OpenTuring.Calculus.Applicative.FirstOrder
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open OpenTuring.FirstOrder (FiniteSymbolTable)
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

def functions : (arity : Nat) → List (FunctionSymbol arity)
  | 0 => [.tester,.substitution,.base]
  | 1 => [.constant,.header]
  | 2 => [.application,.argument]
  | _+3 => []

def relations : (arity : Nat) → List (RelationSymbol arity)
  | 0 => []
  | 1 => []
  | 2 => [.related]
  | _+3 => []

theorem functions_complete {arity : Nat} (symbol : FunctionSymbol arity) :
    symbol ∈ functions arity := by cases symbol <;> simp [functions]
theorem relations_complete {arity : Nat} (symbol : RelationSymbol arity) :
    symbol ∈ relations arity := by cases symbol <;> simp [relations]

theorem functions_distinct (arity : Nat) : (functions arity).Nodup := by
  cases arity with
  | zero => decide
  | succ arity =>
    cases arity with
    | zero => decide
    | succ arity => cases arity <;> simp [functions]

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

def functionTable : FiniteSymbolTable FunctionSymbol :=
  ⟨functions,functions_complete,functions_distinct⟩
def relationTable : FiniteSymbolTable RelationSymbol :=
  ⟨relations,relations_complete,relations_distinct⟩

instance : language.Finite where
  func := functionTable.fintype 3 (by intro _ symbol; cases symbol <;> decide)
  rel := relationTable.fintype 3 (by intro _ symbol; cases symbol <;> decide)

instance : language.Encodable where
  func arity := functionTable.encoding arity
  rel arity := relationTable.encoding arity

def functionRecognition : functionTable.Recognition where
  formula := .mkSigma “k c. (k = 0 ∧ c < 3) ∨ (k = 1 ∧ c < 2) ∨ (k = 2 ∧ c < 2)”
  correct := by
    intro arity code
    cases arity with
    | zero => simp [functionTable,functions] <;> omega
    | succ arity =>
      cases arity with
      | zero => simp [functionTable,functions] <;> omega
      | succ arity =>
        cases arity with
        | zero => simp [functionTable,functions] <;> omega
        | succ arity => simp [functionTable,functions] <;> omega

def relationRecognition : relationTable.Recognition where
  formula := .mkSigma “k c. k = 2 ∧ c < 1”
  correct := by
    intro arity code
    cases arity with
    | zero => simp [relationTable,relations]
    | succ arity =>
      cases arity with
      | zero => simp [relationTable,relations]
      | succ arity =>
        cases arity with
        | zero => simp [relationTable,relations]
        | succ arity => simp [relationTable,relations]

instance : language.LORDefinable :=
  FiniteSymbolTable.languageRecognition (L := language) functionTable relationTable
    functionRecognition relationRecognition

noncomputable instance : coreTheory.Δ₁ := Theory.Δ₁.ofList Syntax.coreSentences
noncomputable instance : readbackTheory.Δ₁ := Theory.Δ₁.ofList Syntax.sentences

end OpenTuring.Calculus.Applicative.FirstOrder
