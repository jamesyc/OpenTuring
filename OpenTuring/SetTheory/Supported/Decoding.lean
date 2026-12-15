module
public import OpenTuring.SetTheory.Supported.DescriptorDomains

/-! Represented total surjective descriptor decoders.  These are the
ordinary lower-stage invariants; the raw decoder is constructed explicitly. -/
@[expose] public section

namespace OpenTuring.SetTheory.Supported

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Graphs

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

def Decoding (pool books level carrier graph : V) : Prop :=
  graph ∈ carrier ^ descriptorDomain pool books level ∧ range graph = carrier

namespace Decoding

theorem function {pool books level carrier graph : V} (decoder : Decoding pool books level carrier graph) :
    graph ∈ carrier ^ descriptorDomain pool books level := decoder.1

theorem onto {pool books level carrier graph : V} (decoder : Decoding pool books level carrier graph) :
    range graph = carrier := decoder.2

theorem exists_descriptor {pool books level carrier graph object : V}
    (decoder : Decoding pool books level carrier graph) (inside : object ∈ carrier) :
    ∃ code tuple, Descriptor pool books level code tuple ∧ (⟨(⟨code, tuple⟩ₖ : V), object⟩ₖ : V) ∈ graph := by
  obtain ⟨pair, entry⟩ := mem_range_iff.mp (decoder.onto.symm ▸ inside)
  have valid := descriptorDomain_pair (mem_of_mem_functions decoder.function entry).1
  exact ⟨kpair.π₁ pair, kpair.π₂ pair, valid.2, valid.1 ▸ entry⟩

theorem descriptor_value {order : DefinableGlobalWellOrder V} {pool books level carrier graph code tuple : V}
    (closed : ClosedPool order pool) (decoder : Decoding pool books level carrier graph)
    (valid : Descriptor pool books level code tuple) :
    value graph (⟨code, tuple⟩ₖ : V) ∈ carrier ∧
      (⟨(⟨code, tuple⟩ₖ : V), value graph (⟨code, tuple⟩ₖ : V)⟩ₖ : V) ∈ graph := by
  have entry := function_value_entry decoder.function (descriptorDomain_reads closed |>.mpr valid)
  exact ⟨(mem_of_mem_functions decoder.function entry).2, entry⟩

theorem unique {pool books level carrier graph pair first second : V}
    (decoder : Decoding pool books level carrier graph)
    (one : (⟨pair, first⟩ₖ : V) ∈ graph) (two : (⟨pair, second⟩ₖ : V) ∈ graph) : first = second := by
  let _ := IsFunction.of_mem decoder.function
  exact IsFunction.unique one two

end Decoding

noncomputable def rawValue (pair : V) : V := tokenVertex (znth (kpair.π₂ pair) (kpair.π₂ (kpair.π₁ pair)))

theorem rawValue_defined : ℒₛₑₜ-function₁[V] (rawValue : V → V) := by
  unfold rawValue tokenVertex
  definability

noncomputable def rawDecoder (pool books : V) : V :=
  functionGraphOver (descriptorDomain pool books 0) rawValue rawValue_defined

theorem rawDecoder_function (pool books : V) : rawDecoder pool books ∈ Pool.atoms pool ^ descriptorDomain pool books 0 := by
  apply functionGraphOver_function
  intro pair member
  have valid := descriptorDomain_pair member
  have index := valid.2.raw_code.2
  have typed := valid.2.tuple.entry index
  exact (Pool.mem_atoms pool (rawValue pair)).mpr ⟨typed.vertex_in, typed.raw_atom⟩

theorem raw_decoding {order : DefinableGlobalWellOrder V} {pool : V}
    (closed : ClosedPool order pool) (books : V) : Decoding pool books 0 (Pool.atoms pool) (rawDecoder pool books) := by
  refine ⟨rawDecoder_function pool books, ?_⟩
  apply mem_ext_iff.mpr
  intro atom
  constructor
  · intro member
    obtain ⟨pair, entry⟩ := mem_range_iff.mp member
    exact (mem_of_mem_functions (rawDecoder_function pool books) entry).2
  · intro member
    have atomInfo := (Pool.mem_atoms pool atom).mp member
    let token : V := ⟨atom, (∅ : V)⟩ₖ
    have tokenType : TokenAt pool 0 token := TokenAt.code closed (closed.natural zero_mem_ω)
      atomInfo.1 PathAt.empty (.inl atomInfo.2) (fun _ => atomInfo.2)
    have finite : InternallyFinite ({token} : V) := by simpa using (InternallyFinite.empty (V := V)).insert token
    have typed : ({token} : V) ⊆ tokens pool 0 := by
      intro point member
      exact (mem_singleton_iff.mp member).symm ▸ (mem_tokens pool 0 token).mpr tokenType
    obtain ⟨tuple, formed, onto⟩ := TokenTuple.enumeration finite typed
    have tokenIn : token ∈ range tuple := onto.symm ▸ mem_singleton_iff.mpr rfl
    obtain ⟨i, entry⟩ := mem_range_iff.mp tokenIn
    have index := formed.sequence.lt_lh_of_mem entry
    let code : V := ⟨lh tuple, i⟩ₖ
    have descriptor : Descriptor pool books 0 code tuple :=
      ⟨formed, .inl ⟨rfl, by simp [code], by simpa only [code, kpair.π₂_kpair] using index⟩⟩
    have reads : rawValue (⟨code, tuple⟩ₖ : V) = atom := by
      simp only [rawValue, code, kpair.π₁_kpair, kpair.π₂_kpair]
      rw [formed.sequence.znth_eq_of_mem entry]
      exact tokenVertex_pair ..
    exact mem_range_iff.mpr ⟨⟨code, tuple⟩ₖ,
      (functionGraphOver_apply _ _ rawValue_defined _ _).mpr
        ⟨(descriptorDomain_reads closed).mpr descriptor, reads.symm⟩⟩

end OpenTuring.SetTheory.Supported
