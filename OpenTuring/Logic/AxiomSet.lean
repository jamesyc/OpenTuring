module

/-! Axiom predicates and theory extension, independent of syntax or proof backend. -/
@[expose] public section
namespace OpenTuring.Logic

abbrev AxiomSet (Sentence : Sort u) := Sentence → Prop

namespace AxiomSet
variable {S : Sort u} {T : Sort v}

/-- Combine any two axiom packages: individual sentences, schemas, or theories. -/
def extend (base extra : AxiomSet S) : AxiomSet S := fun p => base p ∨ extra p

def adjoin (base : AxiomSet S) (sentence : S) : AxiomSet S :=
  extend base (· = sentence)

/-- Inclusion of the base in a theory with one adjoined sentence. -/
theorem mem_adjoin_base {base : AxiomSet S} {sentence p : S} (h : base p) :
    adjoin base sentence p := .inl h

/-- The sentence named by an extension is an axiom of that extension. -/
theorem mem_adjoin_sentence (base : AxiomSet S) (sentence : S) :
    adjoin base sentence sentence := .inr rfl

/-- Check any property on an adjoined theory without depending on its representation. -/
theorem forall_adjoin_iff (base : AxiomSet S) (sentence : S) (property : S → Prop) :
    (∀ p, adjoin base sentence p → property p) ↔
      (∀ p, base p → property p) ∧ property sentence :=
  ⟨fun h => ⟨fun p hp => h p (mem_adjoin_base hp), h sentence (mem_adjoin_sentence base sentence)⟩,
    fun h p hp => hp.elim (h.1 p) (fun same => same.symm ▸ h.2)⟩

/-- Translate every axiom through a selected syntax map. -/
def map (translate : S → T) (axioms : AxiomSet S) : AxiomSet T :=
  fun q => ∃ p, axioms p ∧ translate p = q

theorem map_extend (translate : S → T) (base extra : AxiomSet S) :
    map translate (extend base extra) = extend (map translate base) (map translate extra) := by
  funext q
  apply propext
  constructor
  · rintro ⟨p, hp | hp, eq⟩
    · exact .inl ⟨p, hp, eq⟩
    · exact .inr ⟨p, hp, eq⟩
  · rintro (⟨p, hp, eq⟩ | ⟨p, hp, eq⟩)
    · exact ⟨p, .inl hp, eq⟩
    · exact ⟨p, .inr hp, eq⟩

theorem map_adjoin (translate : S → T) (base : AxiomSet S) (sentence : S) :
    map translate (adjoin base sentence) = adjoin (map translate base) (translate sentence) := by
  funext q
  apply propext
  constructor
  · rintro ⟨p, hp | rfl, eq⟩
    · exact .inl ⟨p, hp, eq⟩
    · exact .inr eq.symm
  · rintro (⟨p, hp, eq⟩ | rfl)
    · exact ⟨p, .inl hp, eq⟩
    · exact ⟨sentence, .inr rfl, rfl⟩

end AxiomSet
end OpenTuring.Logic
