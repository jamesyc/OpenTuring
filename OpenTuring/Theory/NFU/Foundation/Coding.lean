module
public import OpenTuring.Theory.NFU.Foundation.Symbols
public import OpenTuring.FirstOrder.FiniteSymbolTable.Arithmetic

/-! Arithmetic recognition of the NFU proof signature. This recognizes
syntax only; no effective presentation of the infinite axiom schema or
internal proof translator is asserted here. -/
@[expose] public section
namespace OpenTuring.Theory.NFU.Foundation
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open OpenTuring.FirstOrder (FiniteSymbolTable)
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

def functionRecognition : functionTable.Recognition where
  formula := .mkSigma “k c. ⊥”
  correct := by intro k c; simp [functionTable]

def relationRecognition : relationTable.Recognition where
  formula := .mkSigma “k c. (k = 1 ∧ c < 1) ∨ (k = 2 ∧ c < 2)”
  correct := by
    intro k c
    simp only [relationTable]
    have cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ 3 ≤ k := by omega
    rcases cases with rfl | rfl | rfl | later
    · simp [relations]
    · simp [relations]
    · simp [relations]
      omega
    · have empty : (relations k).length = 0 := by
        obtain ⟨i,eq⟩ := Nat.exists_eq_add_of_le later
        rw [eq,Nat.add_comm 3 i]
        rfl
      rw [empty]
      simp
      omega

instance : language.LORDefinable :=
  FiniteSymbolTable.languageRecognition (L := language) functionTable relationTable
    functionRecognition relationRecognition

end OpenTuring.Theory.NFU.Foundation
