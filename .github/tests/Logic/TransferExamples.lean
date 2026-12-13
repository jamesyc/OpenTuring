module
import OpenTuring.Logic.ProofTransfer
import OpenTuring.FirstOrder.DirectTranslation
import OpenTuring.Theory.ZF.Foundation.Models.ProofEquivalence

open OpenTuring.Logic.Membership

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory OpenTuring.FirstOrder OpenTuring.Logic.ProofTransfer

example {L₁ L₂ : Language} [L₁.Eq] [L₂.Eq] {T : Theory L₁} [𝗘𝗤 _ ⪯ T]
    (π : DirectTranslation T L₂) (M : Type) [Tarski.Structure L₁ M] [Nonempty M]
    [M↓[L₁] ⊧* T] [Tarski.Structure.Eq L₁ M] :
    SemanticPreservation (fun p : Sentence L₂ => π.translate p)
      (fun p => (π.Model M)↓[L₂] ⊧ p) (fun q => M↓[L₁] ⊧ q) :=
  fun _ => DirectTranslation.Model.translate_iff

open OpenTuring.SetTheory.Representation OpenTuring.SetTheory.Representation.NDSemantics
open OpenTuring.Logic.Membership

example : DerivationPreservation (fun p => (OpenTuring.Logic.Membership.Foundation.ofSource 0 p).univCl)
    OpenTuring.Theory.ZF.Provable (fun q => (𝗭𝗙 : SetTheory) ⊢ q) :=
  fun _ => source_proof_to_foundation
