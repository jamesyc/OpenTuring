module
public import OpenTuring.SetTheory.Supported.InverseTermination
public import OpenTuring.SetTheory.Supported.ObjectExtensions
public import OpenTuring.SetTheory.Recursion.FiniteInverseChains.Parity

/-! Retention is witnessed by an actual internally finite inverse chain
of even length. Empty objects, literal litters, and singleton extensions
are retained by constructing their terminal chains. -/
@[expose] public section

namespace OpenTuring.SetTheory.Supported

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Recursion.FiniteInverseChains
open OpenTuring.OmegaInterpretation (parity)

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

def Retained (pool types books decoders height object : V) : Prop :=
  Preobject pool types height object ∧
    ∃ count, HasDepth (Inverse pool types books decoders height) object count ∧ parity count = 0

theorem retained_defined (pool types books decoders height : V) :
    ℒₛₑₜ-predicate[V] (Retained pool types books decoders height) := by
  let _ : ℒₛₑₜ-predicate[V] (Preobject pool types height) :=
    Language.DefinableRel₄.comp (P := Preobject) (hP := preobject_defined)
      (Language.DefinableFunction.const pool) (Language.DefinableFunction.const types)
      (Language.DefinableFunction.const height) (Language.DefinableFunction.projection 0)
  let _ := hasDepth_defined (inverse_defined pool types books decoders height)
  unfold Retained
  definability

theorem Retained.preobject {pool types books decoders height object : V}
    (retained : Retained pool types books decoders height object) : Preobject pool types height object := retained.1

theorem Retained.terminates {pool types books decoders height object : V}
    (retained : Retained pool types books decoders height object) :
    ∃ count, HasDepth (Inverse pool types books decoders height) object count :=
  ⟨retained.2.choose, retained.2.choose_spec.1⟩

theorem Retained.even {pool types books decoders height object : V}
    (functional : Functional (Inverse pool types books decoders height))
    (retained : Retained pool types books decoders height object) :
    Recursion.FiniteInverseChains.Even (Inverse pool types books decoders height) object := by
  obtain ⟨count, chain, even⟩ := retained.2
  rw [Recursion.FiniteInverseChains.Even, depth_of_chain (inverse_defined pool types books decoders height) functional chain]
  exact even

theorem Retained.of_even {pool types books decoders height object : V}
    (formed : Preobject pool types height object)
    (terminating : ∃ count, HasDepth (Inverse pool types books decoders height) object count)
    (even : Recursion.FiniteInverseChains.Even (Inverse pool types books decoders height) object) :
    Retained pool types books decoders height object :=
  ⟨formed, depth _ object, depth_spec terminating, even⟩

theorem Retained.terminal {pool types books decoders height object : V}
    (formed : Preobject pool types height object)
    (terminal : ∀ previous, ¬Inverse pool types books decoders height object previous) :
    Retained pool types books decoders height object :=
  ⟨formed, 0, HasDepth.zero terminal, OpenTuring.OmegaInterpretation.parity_zero⟩

theorem Retained.empty (pool types books decoders height : V) :
    Retained pool types books decoders height (emptyPreobject : V) :=
  Retained.terminal (Preobject.empty ..) (fun _ => Inverse.not_empty)

theorem Retained.literal {order : DefinableGlobalWellOrder V} {pool types books decoders height label : V}
    (closed : ClosedPool order pool) (positive : (0 : V) ∈ height) (labelIn : label ∈ Pool.labels pool) :
    Retained pool types books decoders height (literal pool label) := by
  have nonempty := ne_empty_iff_isNonempty.mpr (neighbourhood_nonempty closed labelIn)
  have formed := Preobject.code (pool := pool) (types := types) positive
    (contents := neighbourhood pool label) (by
      rw [typeAt_zero]
      exact fun atom member => ((mem_neighbourhood ..).mp member).1)
  rw [preobjectCode_nonempty nonempty] at formed
  exact Retained.terminal formed (fun _ => Inverse.not_literal)

theorem Inverse.not_singleton {order : DefinableGlobalWellOrder V}
    {pool types books decoders height level object previous : V}
    (closed : ClosedPool order pool) (heightIn : height ∈ pool)
    (codes : ∀ beta ∈ height, beta ≠ 0 → value books beta ⊆ pool)
    (decoding : ∀ beta ∈ height, Decoding pool books beta (typeAt pool types beta) (value decoders beta)) :
    ¬Inverse pool types books decoders height (preobjectCode level ({object} : V)) previous := by
  intro step
  have sourceTyped := step.source.2.2 step.source_nonempty
  have targetTyped := step.target.2.2 step.target_nonempty
  apply alternate_ne_singleton closed (closed.transitive.transitive _ heightIn _ targetTyped.1)
    (closed.transitive.transitive _ heightIn _ sourceTyped.1) (codes _ targetTyped.1)
    (decoding _ targetTyped.1) targetTyped.2
  simpa only [preobjectCode_contents] using step.specification.symm

theorem Retained.singleton {order : DefinableGlobalWellOrder V}
    {pool types books decoders height level object : V}
    (closed : ClosedPool order pool) (heightIn : height ∈ pool) (below : level ∈ height)
    (member : object ∈ typeAt pool types level)
    (codes : ∀ beta ∈ height, beta ≠ 0 → value books beta ⊆ pool)
    (decoding : ∀ beta ∈ height, Decoding pool books beta (typeAt pool types beta) (value decoders beta)) :
    Retained pool types books decoders height (preobjectCode level ({object} : V)) :=
  Retained.terminal (Preobject.code below (fun _ inside => (mem_singleton_iff.mp inside).symm ▸ member))
    (fun _ => Inverse.not_singleton closed heightIn codes decoding)

theorem Retained.not_inverse {pool types books decoders height current previous : V}
    (functional : Functional (Inverse pool types books decoders height))
    (one : Retained pool types books decoders height current)
    (two : Retained pool types books decoders height previous) :
    ¬Inverse pool types books decoders height current previous := by
  intro step
  exact ((parity_flip (inverse_defined pool types books decoders height) functional step two.terminates).mp
    (one.even functional)) (two.even functional)

end OpenTuring.SetTheory.Supported
