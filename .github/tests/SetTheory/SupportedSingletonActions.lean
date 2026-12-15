module
import OTAxiomCheck
import OpenTuring.SetTheory.Supported.SingletonLoweringStability

set_option warningAsError true
assert_not_imported OpenTuring.Theory.NF.Axioms OpenTuring.Theory.NFU.Semantics
  OpenTuring.Theory.I0.UltrapowerSemantics OpenTuring.Machine.PartialRun

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Graphs
open OpenTuring.SetTheory.Supported OpenTuring.SetTheory.Actions

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

example {order : DefinableGlobalWellOrder V}
    {pool types books height families object points first second : V}
    (closed : ClosedPool order pool) (index : height ∈ pool)
    (laws : LowerActionLaws pool types books height families)
    (formed : Preobject pool types height object)
    (support : ObjectSupport pool books height families object points)
    (typed : points ⊆ tokens pool height)
    (one : Automorphism pool books height first) (two : Automorphism pool books height second)
    (agree : ∀ point ∈ points, ∀ target, (⟨point,target⟩ₖ : V) ∈ first →
      (⟨point,target⟩ₖ : V) ∈ second) :
    preobjectAct families first object = preobjectAct families second object :=
  support.actions_agree closed index laws formed typed one two agree

example {pool types books decoders height maps object level source target : V}
    (permutations : ∀ beta ∈ height, Permutation (typeAt pool types beta) (value maps beta))
    (compatible : AlternatesCompatible pool types books decoders height maps)
    (formed : Preobject pool types height object) (below : level ∈ height)
    (edge : (⟨source,target⟩ₖ : V) ∈ value maps level) :
    target ∈ objectExtension pool books decoders (movePreobject maps object) level ↔
      source ∈ objectExtension pool books decoders object level :=
  objectExtension_membership_image permutations compatible formed below edge

run_cmd OTAxiomCheck.check .exact OTAxiomCheck.standard [
  `OpenTuring.SetTheory.Supported.ObjectSupport.actions_agree,
  `OpenTuring.SetTheory.Supported.Automorphism.raise_action_extension,
  `OpenTuring.SetTheory.Supported.objectExtension_move,
  `OpenTuring.SetTheory.Supported.objectExtension_membership_image,
  `OpenTuring.SetTheory.Supported.ObjectSupport.extension_slice_stable]
