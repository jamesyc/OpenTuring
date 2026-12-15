module
public import OpenTuring.SetTheory.Supported.FiniteTypeChains
public import OpenTuring.SetTheory.Supported.TypedSubsets
public import OpenTuring.SetTheory.Supported.Tower

/-! Predicative comprehension for an actual finite list of proper stages of
the internally constructed tower. The support is constructed from the free
parameters, and the lower actions are the suffix derivatives of the top
automorphism. No formula-stability hypothesis is supplied by the caller. -/
@[expose] public section
namespace OpenTuring.SetTheory.Supported.Tower
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.Actions

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {order : DefinableGlobalWellOrder V} (ladder : ClosedLadder order) (top : Ordinal V)

theorem typed_comprehension {length n : Nat} {sorts : Fin n → Fin (length + 2)}
    (levels : Fin (length + 2) → V)
    (bounded : ∀ i, levels i ∈ succ (top : V)) (proper : ∀ i, levels i ≠ 0)
    (increases : ∀ i : Fin (length + 1), levels i.castSucc ∈ levels i.succ)
    (formula : TypedFormula (Fin.cases (Fin.last length).castSucc sorts))
    (parameters : Fin n → V)
    (parameterType : ∀ i, parameters i ∈ value (types ladder top) (levels (sorts i))) :
    ∃ object ∈ value (types ladder top) (levels (Fin.last (length + 1))),
      ∀ x, x ∈ objectExtension (pool ladder top) (books ladder top) (decoders ladder top)
          object (levels (Fin.last length).castSucc) ↔
        x ∈ typeAt (pool ladder top) (types ladder top) (levels (Fin.last length).castSucc) ∧
          formula.Holds (pool ladder top) (types ladder top) (books ladder top)
            (decoders ladder top) levels (x :> parameters) := by
  let chain : ProperTypeChain (pool ladder top) levels :=
    ⟨fun i => ⟨index_in_pool ladder top (bounded i),top.succ.ordinal.of_mem (bounded i),proper i⟩,
      increases⟩
  let objectMaps : V → Fin (length + 2) → V := fun graph sort =>
    value (value (actions ladder top) (levels sort)) (chainTokenMaps (pool ladder top) levels graph sort)
  have objectPermutations : ∀ graph ∈ automorphisms (pool ladder top) (books ladder top)
      (levels (Fin.last (length + 1))), ∀ sort,
      Permutation (typeAt (pool ladder top) (types ladder top) (levels sort)) (objectMaps graph sort) := by
    intro graph graphIn
    exact typed_permutations_of_stages proper (fun i => ordinary ladder top (bounded i) (proper i))
      (chain.token_maps (ladder.closed top) graphIn)
  have objectMembership : ∀ graph ∈ automorphisms (pool ladder top) (books ladder top)
      (levels (Fin.last (length + 1))),
      PreservesTypedMembership (pool ladder top) (books ladder top) (decoders ladder top) levels
        (objectMaps graph) := by
    intro graph graphIn
    exact preservesTypedMembership_of_stages (ladder.closed top) chain.indices
      (fun _ _ next => chain.next next) (raw_decoder ladder top)
      (fun i => lower_decoding ladder top (bounded i))
      (fun i => lower_ordinary ladder top (bounded i))
      (fun i => ordinary ladder top (bounded i) (proper i))
      (chain.token_maps (ladder.closed top) graphIn)
      (chainTokenMaps_adjacent (pool ladder top) levels graph)
  obtain ⟨support,supportFinite,supportTyped,supports⟩ := parameter_support_union parameters
    (fun graph i => objectMaps graph (sorts i)) (by
      intro i
      obtain ⟨points,finite,typed,supported⟩ :=
        (ordinary ladder top (bounded (sorts i)) (proper (sorts i))).support_exists (parameterType i)
      exact chain.raise_support (ladder.closed top) (sorts i) finite typed supported)
  have candidateMap : ∀ graph ∈ automorphisms (pool ladder top) (books ladder top)
      (levels (Fin.last (length + 1))),
      objectMaps graph (Fin.last length).castSucc =
        value (value (maps ladder top (levels (Fin.last (length + 1)))) graph)
          (levels (Fin.last length).castSucc) := by
    intro graph graphIn
    simp only [objectMaps,chainTokenMaps_castSucc,chainTokenMaps_last,maps,
      lowerFamilies_lookup graphIn (increases (Fin.last length)),
      lowerAction_proper (proper (Fin.last length).castSucc)]
  obtain ⟨object,objectIn,extension,_⟩ := comprehension ladder top
    (bounded (Fin.last (length + 1))) (proper (Fin.last (length + 1)))
    (increases (Fin.last length))
    (formula.definedSubset_typed (pool ladder top) (types ladder top) (books ladder top)
      (decoders ladder top) levels parameters) supportFinite supportTyped
    (fun graph graphIn fixed => by
      rw [← candidateMap graph graphIn]
      exact formula.definedSubset_image (objectPermutations graph graphIn)
        (objectMembership graph graphIn) parameters (supports graph graphIn fixed))
  refine ⟨object,objectIn,?_⟩
  intro x
  rw [extension]
  exact formula.mem_definedSubset (pool ladder top) (types ladder top) (books ladder top)
    (decoders ladder top) levels parameters x

end OpenTuring.SetTheory.Supported.Tower
