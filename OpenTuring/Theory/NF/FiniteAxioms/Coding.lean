module
public import OpenTuring.Theory.NF.FiniteAxioms.Theory
public import OpenTuring.FirstOrder.FiniteSymbolTable.Arithmetic
public import Foundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.Theory

/-! Arithmetic recognizers for the finite NF and NF+CS presentations.
This layer adds proof-code interfaces to the independently defined theories;
no logical equality axioms are inserted for the native equality predicate. -/
@[expose] public section
namespace OpenTuring.Theory.NF.FiniteAxioms
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open OpenTuring.FirstOrder (FiniteSymbolTable)
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

def functionRecognition : functionTable.Recognition where
  formula := .mkSigma “k c. (k = 0 ∧ c < 1) ∨ (k = 2 ∧ c < 32)”
  correct := by
    intro k c
    simp only [functionTable]
    have possibilities : k = 0 ∨ k = 1 ∨ k = 2 ∨ 3 ≤ k := by omega
    rcases possibilities with rfl | rfl | rfl | later
    · simp [functions]
    · simp [functions]
    · simp [functions]
    · have empty : (functions k).length = 0 := by
        obtain ⟨i,eq⟩ := Nat.exists_eq_add_of_le later
        rw [eq,Nat.add_comm 3 i]
        rfl
      rw [empty]
      simp
      omega

def relationRecognition : relationTable.Recognition where
  formula := .mkSigma “k c. k = 2 ∧ c < 2”
  correct := by
    intro k c
    simp only [relationTable]
    have possibilities : k = 0 ∨ k = 1 ∨ k = 2 ∨ 3 ≤ k := by omega
    rcases possibilities with rfl | rfl | rfl | later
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

noncomputable instance : coreTheory.Δ₁ := Theory.Δ₁.ofList coreSentences

noncomputable instance : theory.Δ₁ := Theory.Δ₁.ofList Syntax.sentences

end OpenTuring.Theory.NF.FiniteAxioms
