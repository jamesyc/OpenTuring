module
import OTAxiomCheck
import OpenTuring.FirstOrder.InternalHerbrand.Normalization
import OpenTuring.FirstOrder.InternalHerbrand.FiniteContext

set_option warningAsError true
assert_not_imported OpenTuring.Theory.NF.Axioms OpenTuring.Theory.NFU.Syntax
  OpenTuring.Theory.ZF.Axioms OpenTuring.RegisterMachine.Basic

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open OpenTuring.FirstOrder.InternalHerbrand OpenTuring.FirstOrder.InternalProof

example {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    {L : Language} [L.Encodable] [L.LORDefinable] {s : V}
    (proof : DerivableBelow (∅ : Theory L) 0 s) (shape : PrefixSequent L s) :
    ∃ result : V, IsFormulaSet L result ∧
      (∀ q ∈ result, IsQuantifierFree L q) ∧
      DerivableBelow (∅ : Theory L) 0 result ∧
      ∀ q ∈ result, ∃ p ∈ s, Instance L p q := by
  obtain ⟨result,expansion,checked⟩ := extract_sequent proof shape
  exact ⟨result,expansion.formed,expansion.quantifierFree,checked,expansion⟩

example {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
    {L : Language} [L.Encodable] [L.LORDefinable] {p q : V}
    (certificate : Instance L p q) (shape : IsQuantifierFree L p) : p = q :=
  certificate.eq_of_quantifierFree shape

example {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
    {L : Language} [L.Encodable] [L.LORDefinable] (arities : List Nat)
    (body : (n : Nat) → Semisentence L n) (shape : ∀ n, (body n).Open) :
    PrefixSequent L (OpenTuring.FirstOrder.FiniteTheoryCoding.negativeContext
      (arities.map fun n => ∀¹* body n) : V) :=
  negativeContext_prefix (arity := id) arities body shape

run_cmd OTAxiomCheck.check .exact OTAxiomCheck.standard [
  `OpenTuring.FirstOrder.InternalHerbrand.quantifierFree_neg,
  `OpenTuring.FirstOrder.InternalHerbrand.prefixShape_subst,
  `OpenTuring.FirstOrder.InternalHerbrand.Instance.prepend,
  `OpenTuring.FirstOrder.InternalHerbrand.Instance.shift,
  `OpenTuring.FirstOrder.InternalHerbrand.Instance.eq_of_quantifierFree,
  `OpenTuring.FirstOrder.InternalHerbrand.extract,
  `OpenTuring.FirstOrder.InternalHerbrand.extract_sequent,
  `OpenTuring.FirstOrder.InternalHerbrand.normalize_and_extract,
  `OpenTuring.FirstOrder.InternalHerbrand.expand_refutation,
  `OpenTuring.FirstOrder.InternalHerbrand.prefix_quote_neg_allClosure,
  `OpenTuring.FirstOrder.InternalHerbrand.negativeContext_prefix]
