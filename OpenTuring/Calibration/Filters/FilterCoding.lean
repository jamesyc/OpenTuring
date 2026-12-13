module
public import OpenTuring.Calibration.Filters.FilterTheory
public import Foundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.Theory
public import OpenTuring.FirstOrder.FiniteSymbolTable.Arithmetic
@[expose] public section

namespace OpenTuring.Calibration

open OpenTuring.Calculus.RelationEquations

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

def functions : (k : Nat) → List (FunctionSymbol k)
  | 0 => [.constant .J,.constant .D,.constant .T,.constant .S,.constant .U,.constant .E,.constant .I]
  | 1 => [.complement,.choose,.localRelation,.converse]
  | 2 => [.nand,.product]
  | 3 => [.node]
  | _+4 => []

def relations : (k : Nat) → List (RelationSymbol k)
  | 1 => [.chosen]
  | 2 => [.equal]
  | _ => []

theorem functions_complete {k : Nat} (symbol : FunctionSymbol k) : symbol ∈ functions k := by
  cases symbol with
  | constant c => cases c <;> simp [functions]
  | _ => simp [functions]

theorem relations_complete {k : Nat} (symbol : RelationSymbol k) : symbol ∈ relations k := by
  cases symbol <;> simp [relations]

theorem functions_distinct (k : Nat) : (functions k).Nodup := by
  cases k with
  | zero => decide
  | succ k =>
    cases k with
    | zero => decide
    | succ k =>
      cases k with
      | zero => decide
      | succ k => cases k <;> simp [functions]

theorem relations_distinct (k : Nat) : (relations k).Nodup := by
  cases k with
  | zero => decide
  | succ k =>
    cases k with
    | zero => decide
    | succ k => cases k <;> simp [relations]

open OpenTuring.FirstOrder (FiniteSymbolTable)
instance : FilterLanguage.DecidableEq where
  func k := inferInstanceAs (DecidableEq (FunctionSymbol k))
  rel k := inferInstanceAs (DecidableEq (RelationSymbol k))

def filterFunctionTable : FiniteSymbolTable FunctionSymbol where
  symbols := functions
  complete := functions_complete
  distinct := functions_distinct

def filterFunctionRecognition : filterFunctionTable.Recognition where
  formula := .mkSigma “k c. (k = 0 ∧ c < 7) ∨ (k = 1 ∧ c < 4) ∨ (k = 2 ∧ c < 2) ∨ (k = 3 ∧ c < 1)”
  correct := by
    intro k c
    simp only [filterFunctionTable]
    have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ 4 ≤ k := by omega
    rcases hk with rfl | rfl | rfl | rfl | other
    · simp [functions]
    · simp [functions]; omega
    · simp [functions]; omega
    · simp [functions]
    · have none : (functions k).length = 0 := by
        obtain ⟨i,eq⟩ := Nat.exists_eq_add_of_le other
        rw [eq, Nat.add_comm 4 i]
        rfl
      rw [none]
      simp
      omega

def filterRelationTable : FiniteSymbolTable RelationSymbol where
  symbols := relations
  complete := relations_complete
  distinct := relations_distinct

def filterRelationRecognition : filterRelationTable.Recognition where
  formula := .mkSigma “k c. (k = 1 ∧ c < 1) ∨ (k = 2 ∧ c < 1)”
  correct := by
    intro k c
    simp only [filterRelationTable]
    have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ 3 ≤ k := by omega
    rcases hk with rfl | rfl | rfl | other
    · simp [relations]
    · simp [relations]
    · simp [relations]
    · have none : (relations k).length = 0 := by
        obtain ⟨i,eq⟩ := Nat.exists_eq_add_of_le other
        rw [eq,Nat.add_comm 3 i]
        rfl
      rw [none]
      simp
      omega

instance : FilterLanguage.Finite where
  func := filterFunctionTable.fintype 4 (by intro _ symbol; cases symbol <;> decide)
  rel := filterRelationTable.fintype 3 (by intro _ symbol; cases symbol <;> decide)

instance : FilterLanguage.Encodable where
  func k := filterFunctionTable.encoding k
  rel k := filterRelationTable.encoding k

instance : FilterLanguage.LORDefinable :=
  FiniteSymbolTable.languageRecognition (L := FilterLanguage) filterFunctionTable filterRelationTable
    filterFunctionRecognition filterRelationRecognition

noncomputable instance (config : FilterTheoryConfig) : config.theory.Δ₁ :=
  (Theory.Δ₁.ofFinite _ Theory.EqAxiom.finite).add
    (Theory.Δ₁.ofList config.axioms)


end OpenTuring.Calibration
