module
public import OpenTuring.Theory.NF.FiniteAxioms.Symbols
public import Foundation.FirstOrder.LK.Basic

/-! The actual finite first-order theories: twenty-two clauses for NF, and
forty clauses after adjoining the separate Cantorian component. -/
@[expose] public section
namespace OpenTuring.Theory.NF.FiniteAxioms
open FFL FFL.FirstOrder

def coreSentences : List (Sentence language) := coreClauses.map (fun c => Syntax.sentence (.inl c))

def coreTheory : FFL.FirstOrder.Theory language := {p | p ∈ coreSentences}

def theory : FFL.FirstOrder.Theory language := {p | p ∈ Syntax.sentences}

theorem coreSentences_length : coreSentences.length = 22 := rfl

theorem coreTheory_subset : coreTheory ⊆ theory := by
  intro p hp
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hp
  exact List.mem_map.mpr ⟨.inl c,clauses_complete _,rfl⟩

end OpenTuring.Theory.NF.FiniteAxioms
