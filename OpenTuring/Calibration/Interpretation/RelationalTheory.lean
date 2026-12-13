module
public import OpenTuring.Calibration.Interpretation.RelationalLanguage
public import OpenTuring.Calibration.Filters.FilterTheory
public import OpenTuring.FirstOrder.Relationalization.Theory
@[expose] public section

namespace OpenTuring.Calibration

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic
open OpenTuring.FirstOrder

abbrev operationAxioms := Relationalization.operationAxioms (L := FilterLanguage)

def markerExists : FFL.FirstOrder.Sentence GraphLanguage :=
  ∃¹ (⊤ : Semisentence GraphLanguage 1)

abbrev graphAxiomsFor (config : FilterTheoryConfig) :=
  Relationalization.graphAxioms config.axioms [markerExists]

abbrev graphTheoryFor (config : FilterTheoryConfig) :=
  Relationalization.graphTheory config.axioms [markerExists]

abbrev graphAxioms := graphAxiomsFor precedingFilterTheory
abbrev graphTheory := graphTheoryFor precedingFilterTheory

instance (config : FilterTheoryConfig) : 𝗘𝗤 GraphLanguage ⪯ graphTheoryFor config :=
  FFL.Entailment.WeakerThan.ofSubset (Relationalization.eq_subset_graphTheory config.axioms [markerExists])

theorem graphTheoryFor_finite (config : FilterTheoryConfig) : Set.Finite (graphTheoryFor config) :=
  Relationalization.graphTheory_finite config.axioms [markerExists]

abbrev graphTheory_finite := graphTheoryFor_finite precedingFilterTheory

noncomputable instance graphTheoryFor_delta (config : FilterTheoryConfig) : (graphTheoryFor config).Δ₁ :=
  Theory.Δ₁.ofFinite _ (graphTheoryFor_finite config)

abbrev graphTheory_has_operations :=
  @Relationalization.graphTheory_has_operations FilterLanguage (inferInstance : FilterLanguage.Eq) precedingFilterTheory.axioms [markerExists]

theorem graphTheoryFor_of_filter {A : Type} [Nonempty A] [Tarski.Structure FilterLanguage A]
    [Tarski.Structure.Eq FilterLanguage A] (config : FilterTheoryConfig)
    (model : A↓[FilterLanguage] ⊧* config.theory) :
    letI := OpenTuring.FirstOrder.Relationalization.graphStructure (L := FilterLanguage) (A := A)
    A↓[GraphLanguage] ⊧* graphTheoryFor config := by
  apply Relationalization.graphTheory_of_source (L := FilterLanguage) model
  intro p mem
  have eq : p = markerExists := List.mem_singleton.mp mem
  subst p
  simp [markerExists,models_iff]

theorem graphTheory_of_filter {A : Type} [Nonempty A] [Tarski.Structure FilterLanguage A]
    [Tarski.Structure.Eq FilterLanguage A] (model : A↓[FilterLanguage] ⊧* filterTheory) :
    letI := OpenTuring.FirstOrder.Relationalization.graphStructure (L := FilterLanguage) (A := A)
    A↓[GraphLanguage] ⊧* graphTheory :=
  graphTheoryFor_of_filter precedingFilterTheory model

abbrev filterTheory_of_graph :=
  @Relationalization.source_of_graphTheory FilterLanguage (inferInstance : FilterLanguage.Eq) precedingFilterTheory.axioms [markerExists]

end OpenTuring.Calibration
