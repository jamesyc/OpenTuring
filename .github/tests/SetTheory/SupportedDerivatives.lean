module
import OTAxiomCheck
import OpenTuring.SetTheory.Supported.DerivativeChains
import OpenTuring.SetTheory.Supported.RawDecodingEquivariance

set_option warningAsError true
assert_not_imported OpenTuring.Theory.NF.Axioms OpenTuring.Theory.NFU.Semantics
  OpenTuring.Theory.I0.UltrapowerSemantics OpenTuring.Machine.PartialRun

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Supported OpenTuring.SetTheory.Actions

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

example {order : DefinableGlobalWellOrder V} {pool books old level graph : V}
    (auto : Automorphism pool books level graph) (closed : ClosedPool order pool)
    (index : level ∈ pool) (ordinal : IsOrdinal level) (above : old ∈ level) :
    Automorphism pool books old (derivative pool old level graph) :=
  auto.derivative closed index ordinal above

example {order : DefinableGlobalWellOrder V} {pool books old level first second : V}
    (one : Automorphism pool books level first) (two : Automorphism pool books level second)
    (closed : ClosedPool order pool) (index : level ∈ pool) (ordinal : IsOrdinal level)
    (above : old ∈ level) :
    derivative pool old level (SetTheory.compose first second) =
      SetTheory.compose (derivative pool old level first) (derivative pool old level second) :=
  derivative_compose one two closed index ordinal above

example {order : DefinableGlobalWellOrder V} {pool books levels count points : V} {H : V → Prop}
    (chain : LevelChain pool levels count) (closed : ClosedPool order pool)
    (typed : points ⊆ tokens pool (znth levels count))
    (support : Supports (automorphisms pool books (znth levels count)) H points) :
    Supports (automorphisms pool books (znth levels 0))
      (fun graph => H (derivativeChain pool levels graph count))
      (liftChainSupport pool levels count points) :=
  chain.supports_lift closed typed support

example {order : DefinableGlobalWellOrder V} {pool books level graph label labelImage : V}
    (auto : Automorphism pool books level graph) (closed : ClosedPool order pool)
    (index : level ∈ pool) (ordinal : IsOrdinal level) (proper : level ≠ 0)
    (edge : (⟨label,labelImage⟩ₖ : V) ∈ labelDerivative pool level graph) :
    image (atomDerivative pool level graph) (neighbourhood pool label) = neighbourhood pool labelImage :=
  auto.neighbourhood_image closed index ordinal proper edge

example {order : DefinableGlobalWellOrder V} {pool books level graph : V}
    (auto : Automorphism pool books level graph) (closed : ClosedPool order pool) :
    DecodingMaps pool books 0 (rawDecoder pool books) (derivative pool 0 level graph)
      (atomDerivative pool level graph) := auto.raw_decoding_maps closed

run_cmd OTAxiomCheck.check .exact OTAxiomCheck.standard [
  `OpenTuring.SetTheory.Supported.lowerToken_raise,
  `OpenTuring.SetTheory.Supported.Coloured.coordinates_raise,
  `OpenTuring.SetTheory.Supported.derivative_defines,
  `OpenTuring.SetTheory.Supported.Automorphism.derivative,
  `OpenTuring.SetTheory.Supported.derivative_compose,
  `OpenTuring.SetTheory.Supported.derivative_reverse,
  `OpenTuring.SetTheory.Supported.supports_raise,
  `OpenTuring.SetTheory.Supported.levelChain_defines,
  `OpenTuring.SetTheory.Supported.derivativeChain_defines,
  `OpenTuring.SetTheory.Supported.LevelChain.readback,
  `OpenTuring.SetTheory.Supported.LevelChain.lift_finite,
  `OpenTuring.SetTheory.Supported.LevelChain.supports_lift,
  `OpenTuring.SetTheory.Supported.Automorphism.atomDerivative,
  `OpenTuring.SetTheory.Supported.Automorphism.labelDerivative,
  `OpenTuring.SetTheory.Supported.Automorphism.neighbourhood_image,
  `OpenTuring.SetTheory.Supported.raw_decoding_maps]
