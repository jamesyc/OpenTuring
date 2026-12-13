module
public import OpenTuring.Theory.ZF.Foundation.Axioms.Infinity

open OpenTuring.Logic.Membership
@[expose] public section
namespace OpenTuring.SetTheory.Representation.FoundationBridge
open OpenTuring.Logic.Membership
open OpenTuring.Theory.ZF
open OpenTuring.Logic.Membership.Foundation
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

/-- Every actual pinned BasicSetTheory axiom has an exact source-OpenTuring.SetTheory.Representation proof.
No theorem premise stands in for an axiom's derivation. -/
theorem source_bst_axiom {p : SetTheorySentence} (hp : BasicSetTheory p) :
 OpenTuring.Theory.ZF.Provable (axiomSource p) := by
 cases hp with
 | equality p hp => exact source_equality_axiom hp
 | empty_set => exact source_bstEmpty
 | extensionality => exact source_bstExtensionality
 | pairing => exact source_bstPair
 | union => exact source_bstUnion
 | power_set => exact source_bstPower
 | infinity => exact source_bstInfinity
 | foundation => exact source_bstFoundation

end OpenTuring.SetTheory.Representation.FoundationBridge
