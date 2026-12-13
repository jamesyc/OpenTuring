module
public import OpenTuring.Logic.ProofTransfer.Contracts
public import OpenTuring.Theory.ZF.Foundation.Models.ZF
public import OpenTuring.Theory.ZF.Foundation.Deduction.RoundTrip
public import OpenTuring.Theory.ZF.Foundation.Deduction.UniversalClosure
public import OpenTuring.Theory.ZF.Foundation.Axioms.ZF

open OpenTuring.Logic.Membership
@[expose] public section
namespace OpenTuring.SetTheory.Representation.NDSemantics
open OpenTuring.Logic.Membership
open OpenTuring.Theory.ZF
open OpenTuring.Logic.Membership.Foundation
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory FoundationBridge
/-- External proof-existence calibration for EVERY source formula, not only
bottom. Universal closure is explicit, so open formulas are not hidden. -/
theorem source_proof_to_foundation {p : Formula}
 (hp : OpenTuring.Theory.ZF.Provable p) :
 (𝗭𝗙 : SetTheory) ⊢ (ofSource 0 p).univCl := by
 apply SetTheory.complete.{0}
 intro V _ _ _
 rw [models_iff_proposition]
 intro s
 apply (ofSource_semantics 0 ![] s p).mpr
 exact OpenTuring.Logic.Membership.Theory.provable_valid (fun x y : V => x ∈ y) (all_source_zf_axioms_valid V) hp _

/-- Reverse external translation uses the already proved Foundation axiom
calibration, universal de-closure, and exact syntax round-trip equivalence. -/
theorem foundation_proof_to_source {p : Formula}
 (hp : (𝗭𝗙 : SetTheory) ⊢ (ofSource 0 p).univCl) :
 OpenTuring.Theory.ZF.Provable p := by
 have hs := foundation_source_theorem hp foundation_zf_axiom_translation
 obtain ⟨Γ,hΓ,hd⟩ := foundation_source_declose (ofSource 0 p) hs
 exact ⟨Γ,hΓ,ND.ie (toSource_ofSource_equiv p 0 Γ).1 hd⟩

/-- Universal closure preserves ordinary derivability. The forward proof
uses completeness and supplies no algorithm on proof codes. -/
theorem zfDerivationPreservation :
    OpenTuring.Logic.ProofTransfer.DerivationPreservation
      (fun p : Formula => (ofSource 0 p).univCl) OpenTuring.Theory.ZF.Provable
      (fun p => (𝗭𝗙 : SetTheory) ⊢ p) :=
  fun _ hp => source_proof_to_foundation hp

theorem zfDerivation_iff (p : Formula) :
    OpenTuring.Theory.ZF.Provable p ↔ (𝗭𝗙 : SetTheory) ⊢ (ofSource 0 p).univCl :=
  ⟨zfDerivationPreservation p, foundation_proof_to_source⟩

end OpenTuring.SetTheory.Representation.NDSemantics
