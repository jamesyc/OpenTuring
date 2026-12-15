module
public import OpenTuring.Theory.NF.FiniteAxioms.Coding
public import OpenTuring.FirstOrder.InternalHerbrand.FiniteContext
public import OpenTuring.FirstOrder.InternalHerbrand.Normalization

/-! # Herbrand expansions for the literal weak theories

Both the pure twenty-two-clause presentation and its forty-clause extension
have fixed universal quantifier-free axioms. Arbitrary internally coded
refutations therefore normalize to actual finite quantifier-free expansions.
The two endpoints use their actual list axiom recognizers.
-/
@[expose] public section
namespace OpenTuring.Theory.NF.FiniteAxioms
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open OpenTuring.FirstOrder.FiniteTheoryCoding OpenTuring.FirstOrder.InternalHerbrand

variable {V : Type*} [ORingStructure V]

section Prefix
variable [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

theorem sentence_dual_prefix (c : Clause) :
    IsExistentialPrefix language (neg language (⌜Syntax.sentence c⌝ : V)) :=
  prefix_quote_neg_allClosure (Syntax.body c) (Syntax.body_open c)

theorem coreContext_prefix :
    PrefixSequent language (negativeContext coreSentences : V) :=
  negativeContext_prefix coreClauses
    (fun c => Syntax.body (.inl c)) (fun c => Syntax.body_open (.inl c))

theorem context_prefix :
    PrefixSequent language (negativeContext Syntax.sentences : V) :=
  negativeContext_prefix clauses Syntax.body Syntax.body_open

end Prefix

variable [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]

/-- Pure NF endpoint; no Cantorian axiom is used. -/
theorem core_herbrand_of_refutation (proof : Provable coreTheory (^⊥ : V)) :
    Expanded language (negativeContext coreSentences : V) :=
  expand_refutation (T := coreTheory) (negativeContext_formed coreSentences) (negativeContext_closed coreSentences)
    coreContext_prefix (negativeContext_covers coreSentences) proof

/-- The forty literal clauses, with the c3 extra guard remaining separate
metadata rather than an extra logical premise. -/
theorem herbrand_of_refutation (proof : Provable theory (^⊥ : V)) :
    Expanded language (negativeContext Syntax.sentences : V) :=
  expand_refutation (T := theory) (negativeContext_formed Syntax.sentences) (negativeContext_closed Syntax.sentences)
    context_prefix (negativeContext_covers Syntax.sentences) proof

end OpenTuring.Theory.NF.FiniteAxioms
