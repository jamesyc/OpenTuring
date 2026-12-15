module
public import OpenTuring.Theory.NF.FiniteAxioms.Herbrand
public import OpenTuring.FirstOrder.InternalHerbrand.FourArguments

/-! The literal clause bank has four parameter slots. Its Herbrand
certificates therefore give four actual internal term witnesses. This
module only unfolds those fixed four binders; normalization and certificate
semantics are supplied by the generic first-order components. -/
@[expose] public section
namespace OpenTuring.Theory.NF.FiniteAxioms
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open OpenTuring.FirstOrder.InternalHerbrand

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

theorem instance_arguments (clause : Clause) {q : V}
    (h : Instance language (neg language (⌜Syntax.sentence clause⌝ : V)) q) :
    ∃ arguments : Fin 4 → Bootstrapping.Term V language,
      q = ((⌜∼Syntax.body clause⌝ : Bootstrapping.Semiformula V language 4).subst arguments).val :=
  four_arguments (Syntax.body clause) (Syntax.body_open clause) h

section Normalization
variable [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
open OpenTuring.FirstOrder.FiniteTheoryCoding OpenTuring.FirstOrder.InternalProof

/-- An internal refutation yields a proved finite sequent consisting entirely
of negated clause matrices at four actual internal term arguments. -/
theorem herbrand_instances_of_refutation (proof : Provable theory (^⊥ : V)) :
    ∃ result : V, DerivableBelow (∅ : Theory language) 0 result ∧
      ∀ q ∈ result, ∃ clause ∈ clauses,
        ∃ arguments : Fin 4 → Bootstrapping.Term V language,
          q = ((⌜∼Syntax.body clause⌝ : Bootstrapping.Semiformula V language 4).subst arguments).val := by
  obtain ⟨result,expansion,checked⟩ := herbrand_of_refutation proof
  exact ⟨result,checked,expansion_four_arguments clauses Syntax.body Syntax.body_open expansion⟩

/-- The same extraction for the separate pure-NF clause list. -/
theorem core_herbrand_instances_of_refutation (proof : Provable coreTheory (^⊥ : V)) :
    ∃ result : V, DerivableBelow (∅ : Theory language) 0 result ∧
      ∀ q ∈ result, ∃ clause ∈ coreClauses,
        ∃ arguments : Fin 4 → Bootstrapping.Term V language,
          q = ((⌜∼Syntax.body (.inl clause)⌝ : Bootstrapping.Semiformula V language 4).subst arguments).val := by
  obtain ⟨result,expansion,checked⟩ := core_herbrand_of_refutation proof
  exact ⟨result,checked,expansion_four_arguments coreClauses
    (fun c => Syntax.body (.inl c)) (fun c => Syntax.body_open (.inl c)) expansion⟩

end Normalization

end OpenTuring.Theory.NF.FiniteAxioms
