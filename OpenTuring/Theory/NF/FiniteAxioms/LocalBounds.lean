module
public import OpenTuring.Theory.NF.FiniteAxioms.HerbrandBounds
public import OpenTuring.Theory.NF.FiniteAxioms.LocalInstances
public import OpenTuring.FirstOrder.InternalTermEvaluation.TypedVectors

/-! Bounded numerical matrices and their actual transported propositional
proof use the same expansion and the same internal numerical bound. -/
@[expose] public section
namespace OpenTuring.Theory.NF.FiniteAxioms.LocalReading
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open OpenTuring.FirstOrder.InternalHerbrand OpenTuring.FirstOrder.InternalProof
open OpenTuring.FirstOrder.FiniteTheoryCoding
open OpenTuring.ArithmeticModel.TermDefinability

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
variable {Target : Language} [Target.Encodable] [Target.LORDefinable]
variable (read : V → V) (readGraph : 𝚺ᴬ₁.Semisentence 2)
variable (defined : 𝚺ᴬ₁-Function₁ read via readGraph)
variable (formed : ∀ number, IsFormula Target (read number))

theorem instanceCode_read (clause : Clause) {arguments : V}
    (typed : IsTermVec language 4 arguments) :
    ∃ terms : Fin 4 → Bootstrapping.Term V language, SemitermVec.val terms = arguments ∧
      (assignment read readGraph defined formed).formula (HerbrandBounds.instanceCode clause arguments) =
        neg Target (matrix (Target := Target) read (Syntax.body clause)
          (fun i => LocalTerms.term 0 (terms i).val)) := by
  obtain ⟨terms,rfl⟩ := OpenTuring.FirstOrder.InternalTermEvaluation.typed_vector (arity := 4) (scope := 0) typed
  refine ⟨terms,rfl,?_⟩
  have code : HerbrandBounds.instanceCode clause terms.val =
      ((⌜∼Syntax.body clause⌝ : Bootstrapping.Semiformula V language 4).subst terms).val := by
    simp [HerbrandBounds.instanceCode,Sentence.quote_eq]
  rw [code,formula_substitution read readGraph defined formed (∼Syntax.body clause)
    (by simpa using Syntax.body_open clause),
    matrix_neg read formed (Syntax.body clause) (Syntax.body_open clause)]

section Normalization
variable [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
include readGraph defined formed

theorem read_bounded_expansion (bank : List Clause)
    (expanded : Expanded language (negativeContext (bank.map Syntax.sentence) : V)) :
    ∃ result bound : V, DerivableBelow (∅ : Theory Target) 0 result ∧
      ∀ p ∈ result, ∃ clause ∈ bank,
        ∃ arguments : Fin 4 → Bootstrapping.Term V language,
          p = neg Target (matrix (Target := Target) read (Syntax.body clause)
            (fun i => LocalTerms.term 0 (arguments i).val)) ∧
          ∀ term ∈ Numerical.support clause,
            term.val (fun i => LocalTerms.term 0 (arguments i).val) Empty.elim < bound := by
  obtain ⟨source,instances,proof⟩ := expanded
  obtain ⟨bound,bounded⟩ := HerbrandBounds.bound_instances bank source (by
    intro q member
    obtain ⟨original,originalMem,certificate⟩ := instances q member
    obtain ⟨sentence,sentenceMem,rfl⟩ := (mem_negativeContext (bank.map Syntax.sentence) original).mp originalMem
    obtain ⟨clause,clauseMem,rfl⟩ := List.mem_map.mp sentenceMem
    obtain ⟨arguments,eq⟩ := instance_arguments clause certificate
    exact ⟨clause,clauseMem,arguments,eq⟩)
  let a := assignment read readGraph defined formed
  refine ⟨a.sequent source,bound,
    a.transport_sequent (assignment_shift read readGraph defined formed)
      (∅ : Theory Target) proof instances.quantifierFree,?_⟩
  intro p member
  obtain ⟨q,qMem,rfl⟩ := a.mem_sequent.mp member
  obtain ⟨clause,clauseMem,arguments,typed,rfl,small⟩ := bounded q qMem
  obtain ⟨terms,rfl,eq⟩ := instanceCode_read read readGraph defined formed clause typed
  refine ⟨clause,clauseMem,terms,eq,?_⟩
  intro term termMem
  have values : LocalTerms.terms 4 0 (SemitermVec.val terms) =
      matrixToVec (fun i => LocalTerms.term 0 (terms i).val) := by
    simpa using terms_typed terms
  simpa only [values,value_matrix] using small term termMem

theorem read_bounded_refutation (proof : Provable theory (^⊥ : V)) :
    ∃ result bound : V, DerivableBelow (∅ : Theory Target) 0 result ∧
      ∀ p ∈ result, ∃ clause ∈ clauses,
        ∃ arguments : Fin 4 → Bootstrapping.Term V language,
          p = neg Target (matrix (Target := Target) read (Syntax.body clause)
            (fun i => LocalTerms.term 0 (arguments i).val)) ∧
          ∀ term ∈ Numerical.support clause,
            term.val (fun i => LocalTerms.term 0 (arguments i).val) Empty.elim < bound :=
  read_bounded_expansion read readGraph defined formed clauses (herbrand_of_refutation proof)

end Normalization
end OpenTuring.Theory.NF.FiniteAxioms.LocalReading
