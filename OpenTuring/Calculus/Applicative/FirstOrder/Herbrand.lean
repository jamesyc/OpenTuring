module
public import OpenTuring.Calculus.Applicative.FirstOrder.Coding
public import OpenTuring.FirstOrder.InternalHerbrand.FiniteContext
public import OpenTuring.FirstOrder.InternalHerbrand.Normalization
public import OpenTuring.FirstOrder.InternalHerbrand.FourArguments

/-! Actual Herbrand expansions of the literal finite applicative theories.
Every quantified axiom has four slots. Generic cut elimination, extraction,
and typed witness recovery apply to arbitrary proof codes in a PA model. -/
@[expose] public section
namespace OpenTuring.Calculus.Applicative.FirstOrder
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open OpenTuring.FirstOrder.FiniteTheoryCoding OpenTuring.FirstOrder.InternalHerbrand
open OpenTuring.FirstOrder.InternalProof

variable {V : Type*} [ORingStructure V]

section Instances
variable [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

theorem instance_arguments (clause : Clause) {q : V}
    (h : Instance language (neg language (⌜Syntax.sentence clause⌝ : V)) q) :
    ∃ arguments : Fin 4 → Bootstrapping.Term V language,
      q = ((⌜∼Syntax.body clause⌝ : Bootstrapping.Semiformula V language 4).subst arguments).val :=
  four_arguments (Syntax.body clause) (Syntax.body_open clause) h

theorem sentence_dual_prefix (clause : Clause) :
    IsExistentialPrefix language (neg language (⌜Syntax.sentence clause⌝ : V)) :=
  prefix_quote_neg_allClosure (Syntax.body clause) (Syntax.body_open clause)

theorem coreContext_prefix :
    PrefixSequent language (negativeContext Syntax.coreSentences : V) :=
  negativeContext_prefix coreClauses
    (fun c => Syntax.body (.inl c)) (fun c => Syntax.body_open (.inl c))

theorem context_prefix :
    PrefixSequent language (negativeContext Syntax.sentences : V) :=
  negativeContext_prefix clauses Syntax.body Syntax.body_open

end Instances

variable [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]

theorem core_herbrand_of_refutation (proof : Provable coreTheory (^⊥ : V)) :
    Expanded language (negativeContext Syntax.coreSentences : V) :=
  expand_refutation (T := coreTheory) (negativeContext_formed Syntax.coreSentences)
    (negativeContext_closed Syntax.coreSentences) coreContext_prefix
    (negativeContext_covers Syntax.coreSentences) proof

theorem herbrand_of_refutation (proof : Provable readbackTheory (^⊥ : V)) :
    Expanded language (negativeContext Syntax.sentences : V) :=
  expand_refutation (T := readbackTheory) (negativeContext_formed Syntax.sentences)
    (negativeContext_closed Syntax.sentences) context_prefix (negativeContext_covers Syntax.sentences) proof

theorem herbrand_instances_of_refutation (proof : Provable readbackTheory (^⊥ : V)) :
    ∃ result : V, DerivableBelow (∅ : Theory language) 0 result ∧
      ∀ q ∈ result, ∃ clause ∈ clauses,
        ∃ arguments : Fin 4 → Bootstrapping.Term V language,
          q = ((⌜∼Syntax.body clause⌝ : Bootstrapping.Semiformula V language 4).subst arguments).val := by
  obtain ⟨result,expansion,checked⟩ := herbrand_of_refutation proof
  exact ⟨result,checked,expansion_four_arguments clauses Syntax.body Syntax.body_open expansion⟩

theorem core_herbrand_instances_of_refutation (proof : Provable coreTheory (^⊥ : V)) :
    ∃ result : V, DerivableBelow (∅ : Theory language) 0 result ∧
      ∀ q ∈ result, ∃ clause ∈ coreClauses,
        ∃ arguments : Fin 4 → Bootstrapping.Term V language,
          q = ((⌜∼Syntax.coreBody clause⌝ : Bootstrapping.Semiformula V language 4).subst arguments).val := by
  obtain ⟨result,expansion,checked⟩ := core_herbrand_of_refutation proof
  exact ⟨result,checked,expansion_four_arguments coreClauses
    (fun c => Syntax.body (.inl c)) (fun c => Syntax.body_open (.inl c)) expansion⟩

end OpenTuring.Calculus.Applicative.FirstOrder
