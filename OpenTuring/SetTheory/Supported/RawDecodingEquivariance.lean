module
public import OpenTuring.SetTheory.Supported.DecoderImages
public import OpenTuring.SetTheory.Supported.DerivativeGraphs
public import OpenTuring.SetTheory.Supported.RawDerivatives

/-! The raw decoder selects a coordinate vertex. Its equivariance follows
from the exact raised-token readback and functionality of the parent graph. -/
@[expose] public section
namespace OpenTuring.SetTheory.Supported

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Graphs

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem rawDecoder_reads (pool books code tuple object : V) :
    (⟨(⟨code,tuple⟩ₖ : V),object⟩ₖ : V) ∈ rawDecoder pool books ↔
      (⟨code,tuple⟩ₖ : V) ∈ descriptorDomain pool books 0 ∧
        object = tokenVertex (znth tuple (kpair.π₂ code)) := by
  simpa only [rawDecoder,rawValue,kpair.π₁_kpair,kpair.π₂_kpair] using
    functionGraphOver_apply (descriptorDomain pool books 0) rawValue rawValue_defined
      (⟨code,tuple⟩ₖ : V) object

theorem TokenAt.raw_raise {pool token : V} (typed : TokenAt pool 0 token) (level : V) :
    raiseToken token level = (⟨tokenVertex token,({level} : V)⟩ₖ : V) := by
  simp [raiseToken,typed.raw_path]

theorem raw_decoding_maps {order : DefinableGlobalWellOrder V} {pool books level graph : V}
    (closed : ClosedPool order pool) (function : IsFunction graph) :
    DecodingMaps pool books 0 (rawDecoder pool books) (derivative pool 0 level graph)
      (Supported.atomDerivative pool level graph) := by
  intro code tuple mapped object target first second maps sourceEntry imageEntry
  have index := first.raw_code.2
  have targetIndex := second.raw_code.2
  have firstTyped := first.tuple.entry index
  have secondTyped := second.tuple.entry targetIndex
  have readSource := ((rawDecoder_reads pool books code tuple object).mp sourceEntry).2
  have raised := (derivative_readback firstTyped secondTyped).mp (maps.2.2.2 _ index)
  rw [firstTyped.raw_raise level,secondTyped.raw_raise level,← readSource] at raised
  have raw := ((atomDerivative_entry pool level graph object target).mp imageEntry).2.2
  have same := function.unique raised raw
  have readTarget : target = tokenVertex (znth mapped (kpair.π₂ code)) := (kpair_inj same).1.symm
  exact (rawDecoder_reads pool books code mapped target).mpr
    ⟨(descriptorDomain_reads closed).mpr second,readTarget⟩

theorem Automorphism.raw_decoding_maps {order : DefinableGlobalWellOrder V} {pool books level graph : V}
    (auto : Automorphism pool books level graph) (closed : ClosedPool order pool) :
    DecodingMaps pool books 0 (rawDecoder pool books) (derivative pool 0 level graph)
      (Supported.atomDerivative pool level graph) := Supported.raw_decoding_maps closed auto.function

end OpenTuring.SetTheory.Supported
