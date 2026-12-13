module
public import OpenTuring.Theory.ZF.Foundation.Deduction.TheoryProof
public import OpenTuring.Theory.ZF.Foundation.Axioms.BasicTheory
public import OpenTuring.Theory.ZF.Foundation.Axioms.Separation
public import OpenTuring.Theory.ZF.Foundation.Axioms.Replacement.Proof
public import Foundation.FirstOrder.SetTheory.ZF.Model

open OpenTuring.Logic.Membership
@[expose] public section
namespace OpenTuring.SetTheory.Representation.FoundationBridge
open OpenTuring.Logic.Membership
open OpenTuring.Theory.ZF
open OpenTuring.Logic.Membership.Foundation
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
/-- Actual Foundation.ZF axiom translation, without importing unrelated
old gate/calibration or hierarchy-recursion developments. -/
theorem foundation_zf_axiom_translation :
 ∀ p ∈ (𝗭𝗙 : SetTheory), OpenTuring.Theory.ZF.Provable (axiomSource p) := by
 intro p hp
 rcases hp with (hb | hs) | hr
 · exact source_bst_axiom hb
 · cases hs with
   | separation q => exact source_separation_axiom q
 · cases hr with
   | replacement q => exact source_replacement_axiom q
end OpenTuring.SetTheory.Representation.FoundationBridge
