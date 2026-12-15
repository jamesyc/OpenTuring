module
public import OpenTuring.SetTheory.Supported.InverseWitnesses
public import OpenTuring.SetTheory.Recursion.FiniteInverseChains.Depth

/-! The actual preobject inverse terminates internally. Only the earlier
decoder/action invariants enter; termination and depth are derived here. -/
@[expose] public section

namespace OpenTuring.SetTheory.Supported

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Recursion.FiniteInverseChains

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem inverse_terminates {order : DefinableGlobalWellOrder V}
    {pool types books decoders actions height : V}
    (closed : ClosedPool order pool) (heightIn : height ∈ pool) (heightOrdinal : IsOrdinal height)
    (decoding : ∀ level ∈ height, Decoding pool books level (typeAt pool types level) (value decoders level))
    (equivariance : ∀ level ∈ height, level ≠ 0 → ∀ graph ∈ automorphisms pool books level,
      DecodingCommutes pool books level (value decoders level) graph (value (value actions level) graph))
    (raw : ∀ level ∈ height, level ≠ 0 → ∀ graph ∈ automorphisms pool books level,
      value (value (value actions level) graph) 0 = atomDerivative pool level graph) :
    ∀ current, ∃ depth, HasDepth (Inverse pool types books decoders height) current depth := by
  apply terminates order (inverse_defined pool types books decoders height) (literalMember_defined pool)
  · rintro current ⟨previous, step⟩
    exact step.literalWitness
  · rintro current previous label step witness ⟨earlier, next⟩
    exact Inverse.literalDescent closed heightIn heightOrdinal decoding equivariance raw step next witness

theorem inverse_functional {order : DefinableGlobalWellOrder V}
    {pool types books decoders height : V} (closed : ClosedPool order pool) (heightIn : height ∈ pool)
    (codes : ∀ level ∈ height, level ≠ 0 → value books level ⊆ pool)
    (decoding : ∀ level ∈ height, Decoding pool books level (typeAt pool types level) (value decoders level)) :
    Functional (Inverse pool types books decoders height) := by
  intro current first second one two
  exact Inverse.unique closed heightIn codes decoding one two

theorem inverse_depth_defined {order : DefinableGlobalWellOrder V}
    {pool types books decoders height : V} (closed : ClosedPool order pool) (heightIn : height ∈ pool)
    (codes : ∀ level ∈ height, level ≠ 0 → value books level ⊆ pool)
    (decoding : ∀ level ∈ height, Decoding pool books level (typeAt pool types level) (value decoders level)) :
    ℒₛₑₜ-function₁[V] (depth (Inverse pool types books decoders height)) :=
  depth_defined (inverse_defined pool types books decoders height) (inverse_functional closed heightIn codes decoding)

end OpenTuring.SetTheory.Supported
