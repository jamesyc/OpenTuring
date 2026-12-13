module
public import OpenTuring.Calibration.Filters.FilterCoding
public import OpenTuring.FirstOrder.Relationalization.Language
@[expose] public section

namespace OpenTuring.Calibration

open OpenTuring.Calculus.RelationEquations

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

open OpenTuring.FirstOrder

abbrev GraphSymbol := OpenTuring.FirstOrder.Relationalization.GraphSymbol FilterLanguage
abbrev GraphLanguage := OpenTuring.FirstOrder.Relationalization.GraphLanguage FilterLanguage


def graphSymbols : (n : Nat) → List (GraphSymbol n)
  | 0 => []
  | n+1 => (relations (n+1)).map (fun r : RelationSymbol (n+1) => .relation r) ++
      (functions n).map (fun f : FunctionSymbol n => .operation f)

theorem graphSymbols_complete {n : Nat} (symbol : GraphSymbol n) :
    symbol ∈ graphSymbols n := by
  cases symbol with
  | relation r =>
    cases r <;> simp [graphSymbols,relations,List.map_cons,List.map_nil]
  | operation f =>
    exact List.mem_append_right _ (List.mem_map.mpr ⟨f,functions_complete f,rfl⟩)

theorem graphSymbols_distinct (n : Nat) : (graphSymbols n).Nodup := by
  cases n with
  | zero => decide
  | succ n =>
    cases n with
    | zero => decide
    | succ n =>
      cases n with
      | zero => decide
      | succ n =>
        cases n with
        | zero => decide
        | succ n => cases n <;> simp [graphSymbols,relations,functions,List.map_cons,List.map_nil]

instance : GraphLanguage.DecidableEq where
  func _ := inferInstanceAs (DecidableEq Empty)
  rel n := inferInstanceAs (DecidableEq (GraphSymbol n))

def graphFunctionTable : FiniteSymbolTable GraphLanguage.Func where
  symbols _ := []
  complete f := f.elim
  distinct _ := List.nodup_nil

def graphFunctionRecognition : graphFunctionTable.Recognition where
  formula := .mkSigma “arity tag. ⊥”
  correct _ _ := by simp [graphFunctionTable]

def graphRelationTable : FiniteSymbolTable GraphSymbol where
  symbols := graphSymbols
  complete := graphSymbols_complete
  distinct := graphSymbols_distinct

def graphRelationRecognition : graphRelationTable.Recognition where
  formula := .mkSigma “arity tag. (arity = 1 ∧ tag < 8) ∨ (arity = 2 ∧ tag < 5) ∨
    (arity = 3 ∧ tag < 2) ∨ (arity = 4 ∧ tag = 0)”
  correct := by
    intro n tag
    simp only [graphRelationTable]
    rcases (show n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ 5 ≤ n by omega) with
      rfl | rfl | rfl | rfl | rfl | bigger
    · simp [graphSymbols]
    · simp [graphSymbols,relations,functions,List.map_cons,List.map_nil]
    · simp [graphSymbols,relations,functions,List.map_cons,List.map_nil]
    · simp [graphSymbols,relations,functions,List.map_cons,List.map_nil]; omega
    · simp [graphSymbols,relations,functions,List.map_cons,List.map_nil]
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le bigger
      rw [Nat.add_comm 5 k]
      simp [graphSymbols,relations,functions,List.map_nil]

instance : GraphLanguage.Finite where
  func := graphFunctionTable.fintype 0 (fun f => f.elim)
  rel := graphRelationTable.fintype 5 (by
    intro _ symbol
    cases symbol with
    | relation r => cases r <;> decide
    | operation f => cases f <;> decide)

instance : GraphLanguage.Encodable where
  func k := graphFunctionTable.encoding k
  rel k := graphRelationTable.encoding k

instance : GraphLanguage.LORDefinable :=
  FiniteSymbolTable.languageRecognition (L := GraphLanguage) graphFunctionTable graphRelationTable
    graphFunctionRecognition graphRelationRecognition


@[simp] theorem graphLanguage_no_function {M : Type*} [ORingStructure M]
    {arity code : M} : ¬GraphLanguage.IsFunc arity code := by
  change ¬(⊥ : Semisentence ℒₒᵣ 2).Evalb ![arity,code]
  simp

end OpenTuring.Calibration
