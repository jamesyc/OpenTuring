module
public import OpenTuring.Theory.NF.FinitePresentation.WK.Coding
public import OpenTuring.Theory.NF.FinitePresentation.WK.Proofs
public import OpenTuring.FirstOrder.FiniteTheoryCoding
public import OpenTuring.FirstOrder.ProofInternalization

/-! Uniform internal proof transport from the fixed pure-membership NF
presentation to the WK core. The only external choices are the finite stock
of actual axiom derivations. Source proof codes and their formulas may be
nonstandard; the logical inference induction is internal to PA. -/
@[expose] public section
namespace OpenTuring.Theory.NF.FinitePresentation.WK
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open OpenTuring.FirstOrder

variable {V : Type u} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

theorem axiom_internal (p : V) (member : p ∈ Foundation.theory.Δ₁Class) :
    Bootstrapping.Provable FiniteAxioms.coreTheory p := by
  obtain ⟨q,hq,rfl⟩ := (FiniteTheoryCoding.mem_class_iff Foundation.sentences p).mp member
  have checked := ProofInternalization.numeral_proof (V := V) (axiomProof q hq)
  rw [quote_translate] at checked
  exact ⟨_,checked⟩

variable [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]

theorem internal_provable {p : V} (proof : Bootstrapping.Provable Foundation.theory p) :
    Bootstrapping.Provable FiniteAxioms.coreTheory p :=
  RelationalCodeInclusion.provable relation_included axiom_internal proof

theorem internal_refutation (proof : Bootstrapping.Provable Foundation.theory (^⊥ : V)) :
    Bootstrapping.Provable FiniteAxioms.coreTheory (^⊥ : V) := internal_provable proof

end OpenTuring.Theory.NF.FinitePresentation.WK
