module
import OpenTuring.FirstOrder.Relationalization.Theory

set_option warningAsError true in
assert_not_imported OpenTuring.Calibration.Interpretation.RelationalTheory

open FFL FFL.FirstOrder OpenTuring.FirstOrder.Relationalization

example (arity : Nat) : outputPosition arity = 0 := rfl

example {L : Language} [L.Eq] {A : Type} [Tarski.Structure L A] [Tarski.Structure.Eq L A]
    {n : Nat} (p : Semisentence L n) (env : Fin n → A) :
    letI := graphStructure (L := L) (A := A)
    (graphFormula p).Evalb env ↔ p.Evalb env :=
  graphFormula_eval p env

example {L : Language} [L.Eq] {A : Type} [Tarski.Structure (GraphLanguage L) A]
    (graphs : HasOperationGraphs (L := L) (A := A)) :
    @graphStructure L A (restoreStructure graphs) = (inferInstance : Tarski.Structure (GraphLanguage L) A) :=
  restoreStructure_relational graphs

example {L : Language} {A : Type} [original : Tarski.Structure L A] :
    letI := graphStructure (L := L) (A := A)
    restoreStructure (graphStructure_has_operations (L := L) (A := A)) = original :=
  restoreStructure_graph

example {L : Language} [L.Eq] {A : Type} [Nonempty A]
    [Tarski.Structure (GraphLanguage L) A] [Tarski.Structure.Eq (GraphLanguage L) A]
    (source : List (Sentence L)) (extra : List (Sentence (GraphLanguage L)))
    (model : A↓[GraphLanguage L] ⊧* graphTheory source extra) :
    letI := restoreStructure (graphTheory_has_operations model)
    A↓[L] ⊧* (𝗘𝗤 L ∪ {p | p ∈ source}) :=
  source_of_graphTheory model
