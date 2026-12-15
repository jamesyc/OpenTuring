module
import OTAxiomCheck
import OpenTuring.SetTheory.Supported.SmallConjugation
import OpenTuring.SetTheory.Supported.InverseWitnesses
import OpenTuring.SetTheory.Supported.StageDecoderBounds
import OpenTuring.SetTheory.Supported.InducedActions
import OpenTuring.SetTheory.Supported.InducedDecoding
import OpenTuring.SetTheory.Supported.SymmetricComprehension

set_option warningAsError true in
assert_not_imported OpenTuring.Theory.NF.Axioms OpenTuring.Theory.NFU.Semantics
  OpenTuring.Theory.I0.UltrapowerSemantics OpenTuring.Machine.PartialRun

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Supported
open OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.Actions

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

example {order : DefinableGlobalWellOrder V} {pool : V}
    (closed : ClosedPool order pool) (books : V) :
    Decoding pool books 0 (Pool.atoms pool) (rawDecoder pool books) := raw_decoding closed books

example {order : DefinableGlobalWellOrder V} {pool books decoder beta delta carrier X Y : V}
    (closed : ClosedPool order pool) (betaIn : beta ∈ pool) (deltaIn : delta ∈ pool)
    (codes : beta ≠ 0 → value books beta ⊆ pool) (decoding : Decoding pool books beta carrier decoder)
    (first : X ⊆ carrier) (second : Y ⊆ carrier)
    (same : alternate pool books decoder beta delta X = alternate pool books decoder beta delta Y) : X = Y :=
  alternate_injective closed betaIn deltaIn codes decoding first second same

example {order : DefinableGlobalWellOrder V} {pool types books decoders height current first second : V}
    (closed : ClosedPool order pool) (heightIn : height ∈ pool)
    (codes : ∀ level ∈ height, level ≠ 0 → value books level ⊆ pool)
    (decoding : ∀ level ∈ height, Decoding pool books level (typeAt pool types level) (value decoders level))
    (one : Inverse pool types books decoders height current first)
    (two : Inverse pool types books decoders height current second) : first = second :=
  Inverse.unique closed heightIn codes decoding one two

example {next small pool books decoders height families objects pair output : V}
    (entry : (⟨pair, output⟩ₖ : V) ∈ namedDecoder next small pool books decoders height families objects) :
    output ∈ objects ∧ NamedRead small pool books decoders height families objects pair output :=
  (namedDecoder_entry.mp entry).2

example {order : DefinableGlobalWellOrder V} {pool types books actions height : V}
    (closed : ClosedPool order pool) (index : height ∈ pool) (ordinal : IsOrdinal height)
    (earlier : ∀ beta ∈ height, beta ≠ 0 →
      StageActionLaws pool books beta (typeAt pool types beta) (value actions beta)) :
    LowerActionLaws pool types books height (lowerFamilies pool books actions height) :=
  lowerFamilies_laws closed index ordinal earlier

run_cmd OTAxiomCheck.check .exact OTAxiomCheck.standard [
  `OpenTuring.SetTheory.Supported.small_pool_conjugation,
  `OpenTuring.SetTheory.Supported.small_pool_tuple_conjugation,
  `OpenTuring.SetTheory.Supported.literal_injective,
  `OpenTuring.SetTheory.Supported.Preobject.in_outer,
  `OpenTuring.SetTheory.Supported.raw_decoding,
  `OpenTuring.SetTheory.Supported.alternate_defines,
  `OpenTuring.SetTheory.Supported.alternate_two_members,
  `OpenTuring.SetTheory.Supported.alternate_injective,
  `OpenTuring.SetTheory.Supported.inverse_defines,
  `OpenTuring.SetTheory.Supported.Inverse.unique,
  `OpenTuring.SetTheory.Supported.movePreobject_compose,
  `OpenTuring.SetTheory.Supported.movePreobject_literal,
  `OpenTuring.SetTheory.Supported.decoded_literal_in_closure,
  `OpenTuring.SetTheory.Supported.decoded_literal_vertex_bound,
  `OpenTuring.SetTheory.Supported.Inverse.literalDescent,
  `OpenTuring.SetTheory.Supported.inverse_terminates,
  `OpenTuring.SetTheory.Supported.retained_extensionality,
  `OpenTuring.SetTheory.Supported.retained_extension_exists_preserving,
  `OpenTuring.SetTheory.Supported.stage_comprehension,
  `OpenTuring.SetTheory.Supported.stageActions_laws,
  `OpenTuring.SetTheory.Supported.lowerFamilies_laws,
  `OpenTuring.SetTheory.Supported.lowerFamilies_decoderMaps,
  `OpenTuring.SetTheory.Supported.lowerFamilies_alternates,
  `OpenTuring.SetTheory.Supported.small_pool_descriptor_conjugation,
  `OpenTuring.SetTheory.Supported.pattern_defines,
  `OpenTuring.SetTheory.Supported.pattern_injective_on_support,
  `OpenTuring.SetTheory.Supported.Name.unique,
  `OpenTuring.SetTheory.Supported.namedDecoder_function,
  `OpenTuring.SetTheory.Supported.namedDecoder_commutes,
  `OpenTuring.SetTheory.Supported.namedDecoder_support,
  `OpenTuring.SetTheory.Supported.namedDecoder_onto,
  `OpenTuring.SetTheory.Supported.stage_namedDecoder,
  `OpenTuring.SetTheory.Supported.stage_objects_in_outer]
