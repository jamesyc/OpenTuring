module
public import OpenTuring.Theory.NF.FinitePresentation.WK.Internal
public import OpenTuring.Theory.NF.FinitePresentation.WK.CantorianProofs
public import OpenTuring.Theory.NF.FinitePresentation.Foundation.CantorianCoding

/-! Uniform internal transport for the optional Cantorian extension. -/
@[expose] public section
namespace OpenTuring.Theory.NF.FinitePresentation.WK
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open OpenTuring.FirstOrder

variable {V : Type u} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

theorem csAxiom_internal (p : V) (member : p ∈ Foundation.withCStheory.Δ₁Class) :
    Bootstrapping.Provable FiniteAxioms.theory p := by
  obtain ⟨q,hq,rfl⟩ := (FiniteTheoryCoding.mem_class_iff Foundation.sentencesWithCS p).mp member
  have checked := ProofInternalization.numeral_proof (V := V) (csAxiomProof q hq)
  rw [quote_translate] at checked
  exact ⟨_,checked⟩

variable [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]

theorem internal_withCS_provable {p : V} (proof : Bootstrapping.Provable Foundation.withCStheory p) :
    Bootstrapping.Provable FiniteAxioms.theory p :=
  RelationalCodeInclusion.provable relation_included csAxiom_internal proof

theorem internal_withCS_refutation (proof : Bootstrapping.Provable Foundation.withCStheory (^⊥ : V)) :
    Bootstrapping.Provable FiniteAxioms.theory (^⊥ : V) := internal_withCS_provable proof

end OpenTuring.Theory.NF.FinitePresentation.WK
