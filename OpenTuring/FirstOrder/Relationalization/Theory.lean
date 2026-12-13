module
public import OpenTuring.FirstOrder.Relationalization.Operations
@[expose] public section

namespace OpenTuring.FirstOrder.Relationalization

open FFL FFL.FirstOrder

variable {L : Language} [L.Eq]

def operationAxioms : Theory (GraphLanguage L) :=
  (Set.range fun f : (Σ k, L.Func k) => operationTotal f.2) ∪
    (Set.range fun f : (Σ k, L.Func k) => operationUnique f.2)

/-- Translated source axioms follow any extra axioms in their original order. -/
def graphAxioms (source : List (Sentence L)) (extra : List (Sentence (GraphLanguage L))) :
    Theory (GraphLanguage L) :=
  {p | p ∈ extra ++ source.map graphFormula}

def graphTheory (source : List (Sentence L)) (extra : List (Sentence (GraphLanguage L))) :
    Theory (GraphLanguage L) :=
  (𝗘𝗤 (GraphLanguage L) ∪ operationAxioms) ∪ graphAxioms source extra

theorem eq_subset_graphTheory (source : List (Sentence L)) (extra : List (Sentence (GraphLanguage L))) :
    𝗘𝗤 (GraphLanguage L) ⊆ graphTheory source extra :=
  fun _ mem => Or.inl (Or.inl mem)

theorem graphTheory_finite [L.Finite] [(GraphLanguage L).Finite]
    (source : List (Sentence L)) (extra : List (Sentence (GraphLanguage L))) :
    Set.Finite (graphTheory source extra) := by
  letI : Fintype (Σ k, L.Func k) := Language.Finite.func (L := L)
  have finiteOps : Set.Finite (operationAxioms (L := L)) :=
    Set.Finite.union (Set.finite_range _) (Set.finite_range _)
  exact (Theory.EqAxiom.finite.union finiteOps).union (List.finite_toSet _)

variable {source : List (Sentence L)} {extra : List (Sentence (GraphLanguage L))}

theorem graphTheory_has_operations {A : Type*} [Nonempty A] [Tarski.Structure (GraphLanguage L) A]
    [Tarski.Structure.Eq (GraphLanguage L) A] (model : A↓[GraphLanguage L] ⊧* graphTheory source extra) :
    HasOperationGraphs (L := L) (A := A) where
  total symbol := (operationTotal_eval symbol).mp
    ((models_theory_iff.mp model) _ (Or.inl (Or.inr (Or.inl ⟨⟨_,symbol⟩,rfl⟩))))
  unique symbol args a b first second := (operationUnique_eval symbol).mp
    ((models_theory_iff.mp model) _ (Or.inl (Or.inr (Or.inr ⟨⟨_,symbol⟩,rfl⟩))))
      a b args first second

theorem graphTheory_of_source {A : Type*} [Nonempty A] [Tarski.Structure L A]
    [Tarski.Structure.Eq L A] (model : A↓[L] ⊧* (𝗘𝗤 L ∪ {p | p ∈ source}))
    (extraTrue : letI := graphStructure (L := L) (A := A); ∀ p ∈ extra, A↓[GraphLanguage L] ⊧ p) :
    letI := graphStructure (L := L) (A := A)
    A↓[GraphLanguage L] ⊧* graphTheory source extra := by
  letI := graphStructure (L := L) (A := A)
  letI : Tarski.Structure.Eq (GraphLanguage L) A := graphStructure_eq (L := L)
  apply models_theory_iff.mpr
  rintro p ((equality | (⟨⟨k,symbol⟩,rfl⟩ | ⟨⟨k,symbol⟩,rfl⟩)) | transported)
  · exact models_theory_iff.mp (inferInstance : A↓[GraphLanguage L] ⊧* 𝗘𝗤 (GraphLanguage L)) p equality
  · exact (operationTotal_eval symbol).mpr ((graphStructure_has_operations (L := L) (A := A)).total symbol)
  · exact (operationUnique_eval symbol).mpr fun a b args =>
      (graphStructure_has_operations (L := L) (A := A)).unique symbol args a b
  · rcases List.mem_append.mp transported with added | originalMember
    · exact extraTrue p added
    · obtain ⟨original,mem,rfl⟩ := List.mem_map.mp originalMember
      have h : original.Evalb (![] : Fin 0 → A) := (models_theory_iff.mp model) _ (Or.inr mem)
      exact (graphFormula_eval original _).mpr h

theorem source_of_graphTheory {A : Type*} [Nonempty A] [structure' : Tarski.Structure (GraphLanguage L) A]
    [Tarski.Structure.Eq (GraphLanguage L) A] (model : A↓[GraphLanguage L] ⊧* graphTheory source extra) :
    letI := restoreStructure (graphTheory_has_operations model)
    A↓[L] ⊧* (𝗘𝗤 L ∪ {p | p ∈ source}) := by
  let graphs := graphTheory_has_operations model
  letI := restoreStructure graphs
  letI : Tarski.Structure.Eq L A := restoreStructure_eq graphs
  have restored : @graphStructure L A (restoreStructure graphs) = structure' :=
    restoreStructure_relational graphs
  apply models_theory_iff.mpr
  rintro p (equality | member)
  · exact models_theory_iff.mp (inferInstance : A↓[L] ⊧* 𝗘𝗤 L) p equality
  · let φ := graphFormula p
    have member' : φ ∈ graphTheory source extra := Or.inr (List.mem_append.mpr (.inr (List.mem_map.mpr ⟨p,member,rfl⟩)))
    have truth : @Semiformula.Evalb (GraphLanguage L) A 0 structure' (![] : Fin 0 → A) φ :=
      (models_theory_iff.mp model) _ member'
    rw [← restored] at truth
    exact (graphFormula_eval p (![] : Fin 0 → A)).mp truth

end OpenTuring.FirstOrder.Relationalization
