module
public import OpenTuring.SetTheory.Supported.RawDerivatives

/-! Identity and composition for the represented action on raw atoms. -/
@[expose] public section

namespace OpenTuring.SetTheory.Supported

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.Actions

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem atom_singleton_token {order : DefinableGlobalWellOrder V} {pool level atom : V}
    (closed : ClosedPool order pool) (index : level ∈ pool) (ordinal : IsOrdinal level)
    (proper : level ≠ 0) (atomIn : atom ∈ Pool.atoms pool) :
    TokenAt pool level (⟨atom, ({level} : V)⟩ₖ : V) := by
  obtain ⟨inside, isAtom⟩ := (Pool.mem_atoms ..).mp atomIn
  exact TokenAt.code closed index inside (PathAt.singleton ordinal proper) (Or.inl isAtom) (fun _ => isAtom)

theorem atomDerivative_identity {order : DefinableGlobalWellOrder V} {pool level : V}
    (closed : ClosedPool order pool) (index : level ∈ pool) (ordinal : IsOrdinal level)
    (proper : level ≠ 0) :
    atomDerivative pool level (SetTheory.identity (tokens pool level)) = SetTheory.identity (Pool.atoms pool) := by
  apply pathSlice_identity
  intro atom atomIn
  exact (mem_tokens ..).mpr (atom_singleton_token closed index ordinal proper atomIn)

theorem atomDerivative_compose {order : DefinableGlobalWellOrder V} {pool books level first second : V}
    (one : Automorphism pool books level first) (two : Automorphism pool books level second)
    (closed : ClosedPool order pool) (index : level ∈ pool) (ordinal : IsOrdinal level)
    (proper : level ≠ 0) :
    atomDerivative pool level (SetTheory.compose first second) =
      SetTheory.compose (atomDerivative pool level first) (atomDerivative pool level second) := by
  have stable {graph : V} (auto : Automorphism pool books level graph) :
      ∀ source target, (⟨source, target⟩ₖ : V) ∈ graph →
        (tokenVertex source ∈ Pool.atoms pool ↔ tokenVertex target ∈ Pool.atoms pool) := by
    intro source target entry
    rw [Pool.mem_atoms, Pool.mem_atoms]
    exact ⟨fun h => ⟨(auto.target_type entry).vertex_in, (auto.atoms entry).mp h.2⟩,
      fun h => ⟨(auto.source_type entry).vertex_in, (auto.atoms entry).mpr h.2⟩⟩
  exact pathSlice_compose one two (fun _ member => atom_singleton_token closed index ordinal proper member)
    (stable one) (stable two)

end OpenTuring.SetTheory.Supported
