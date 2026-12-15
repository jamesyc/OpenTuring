module
public import OpenTuring.Theory.NF.FiniteAxioms.LocalReading
public import OpenTuring.Theory.NF.FiniteAxioms.HerbrandInstances
public import OpenTuring.FirstOrder.InternalPropositional.Proofs

/-! Internal proof transport from the actual clause expansions to their
numerically grounded target-language matrices. The only client data is the
definable formula family reading a number; all normalization, grounding,
and sequent-proof transport is constructed by the library. -/
@[expose] public section
namespace OpenTuring.Theory.NF.FiniteAxioms.LocalReading
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open OpenTuring.FirstOrder.InternalHerbrand OpenTuring.FirstOrder.InternalProof
open OpenTuring.FirstOrder.FiniteTheoryCoding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
variable {Target : Language} [Target.Encodable] [Target.LORDefinable]
variable (read : V → V) (readGraph : 𝚺ᴬ₁.Semisentence 2)
variable (defined : 𝚺ᴬ₁-Function₁ read via readGraph)
variable (formed : ∀ number, IsFormula Target (read number))

theorem instance_read (clause : Clause) {q : V}
    (certificate : Instance language (neg language (⌜Syntax.sentence clause⌝ : V)) q) :
    ∃ arguments : Fin 4 → Bootstrapping.Term V language,
      (assignment read readGraph defined formed).formula q =
        neg Target (matrix (Target := Target) read (Syntax.body clause)
          (fun i => LocalTerms.term 0 (arguments i).val)) := by
  obtain ⟨arguments,rfl⟩ := instance_arguments clause certificate
  refine ⟨arguments,?_⟩
  rw [formula_substitution read readGraph defined formed (∼Syntax.body clause)
    (by simpa using Syntax.body_open clause),
    matrix_neg read formed (Syntax.body clause) (Syntax.body_open clause)]

section Normalization
variable [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
include readGraph defined formed

theorem read_expansion (bank : List Clause)
    (expanded : Expanded language (negativeContext (bank.map Syntax.sentence) : V)) :
    ∃ result : V, DerivableBelow (∅ : Theory Target) 0 result ∧
      ∀ p ∈ result, ∃ clause ∈ bank,
        ∃ arguments : Fin 4 → Bootstrapping.Term V language,
          p = neg Target (matrix (Target := Target) read (Syntax.body clause)
            (fun i => LocalTerms.term 0 (arguments i).val)) := by
  obtain ⟨source,instances,proof⟩ := expanded
  let a := assignment read readGraph defined formed
  refine ⟨a.sequent source,
    a.transport_sequent (assignment_shift read readGraph defined formed)
      (∅ : Theory Target) proof instances.quantifierFree,?_⟩
  intro p member
  obtain ⟨q,qMem,rfl⟩ := a.mem_sequent.mp member
  obtain ⟨original,originalMem,certificate⟩ := instances q qMem
  obtain ⟨sentence,sentenceMem,rfl⟩ := (mem_negativeContext (bank.map Syntax.sentence) original).mp originalMem
  obtain ⟨clause,clauseMem,rfl⟩ := List.mem_map.mp sentenceMem
  obtain ⟨arguments,eq⟩ := instance_read read readGraph defined formed clause certificate
  exact ⟨clause,clauseMem,arguments,eq⟩

theorem read_refutation (proof : Provable theory (^⊥ : V)) :
    ∃ result : V, DerivableBelow (∅ : Theory Target) 0 result ∧
      ∀ p ∈ result, ∃ clause ∈ clauses,
        ∃ arguments : Fin 4 → Bootstrapping.Term V language,
          p = neg Target (matrix (Target := Target) read (Syntax.body clause)
            (fun i => LocalTerms.term 0 (arguments i).val)) :=
  read_expansion read readGraph defined formed clauses (herbrand_of_refutation proof)

theorem read_core_refutation (proof : Provable coreTheory (^⊥ : V)) :
    ∃ result : V, DerivableBelow (∅ : Theory Target) 0 result ∧
      ∀ p ∈ result, ∃ clause ∈ coreClauses.map Sum.inl,
        ∃ arguments : Fin 4 → Bootstrapping.Term V language,
          p = neg Target (matrix (Target := Target) read (Syntax.body clause)
            (fun i => LocalTerms.term 0 (arguments i).val)) := by
  apply read_expansion read readGraph defined formed
  simpa [List.map_map,coreSentences,Function.comp_def] using core_herbrand_of_refutation proof

end Normalization
end OpenTuring.Theory.NF.FiniteAxioms.LocalReading
