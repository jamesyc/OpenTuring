module
public import OpenTuring.FirstOrder.FiniteSymbolTable
public import Foundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.Language

/-! Arithmetic recognition is additional evidence about a finite symbol table. -/
@[expose] public section
namespace OpenTuring.FirstOrder
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

/-- A selected arithmetic formula recognizes the valid numeric indices of a table. -/
structure FiniteSymbolTable.Recognition {Symbol : Nat → Type u}
    (table : FiniteSymbolTable Symbol) where
  formula : 𝚺ᴬ₀.Semisentence 2
  correct : ∀ arity code : Nat, code < (table.symbols arity).length ↔
    ℕ ⊧/![arity, code] formula.val

theorem FiniteSymbolTable.Recognition.recognizes_code {Symbol : Nat → Type u}
    [∀ k, DecidableEq (Symbol k)] {table : FiniteSymbolTable Symbol}
    (recognition : table.Recognition) {arity code : Nat} :
    code ∈ Set.range (table.encoding arity).encode ↔
      ℕ ⊧/![arity, code] recognition.formula.val :=
  (listCoding_range _ (table.distinct arity) table.complete code).trans
    (recognition.correct arity code)

/-- Supply arithmetic recognizers only at the effective-language boundary. -/
@[instance_reducible] def FiniteSymbolTable.languageRecognition {L : Language} [L.DecidableEq]
    (functions : FiniteSymbolTable L.Func) (relations : FiniteSymbolTable L.Rel)
    (functionRecognition : functions.Recognition) (relationRecognition : relations.Recognition) :
    letI : L.Encodable := ⟨functions.encoding, relations.encoding⟩
    L.LORDefinable := by
  letI : L.Encodable := ⟨functions.encoding, relations.encoding⟩
  exact ⟨functionRecognition.formula, relationRecognition.formula,
    functionRecognition.recognizes_code, relationRecognition.recognizes_code⟩

end OpenTuring.FirstOrder
