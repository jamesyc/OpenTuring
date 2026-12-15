module
public import OpenTuring.SetTheory.Supported.TypedTower
public import OpenTuring.SetTheory.Supported.TowerSingletonLowering

/-! Unrestricted comprehension for a fixed typed formula. A subset stable
under a chain action is raised one singleton step, represented one stage
higher, and lowered by the proved singleton-lowering construction. The
induction concerns only the ordinary finite list of sorts. -/
@[expose] public section
namespace OpenTuring.SetTheory.Supported.Tower
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.Actions

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {order : DefinableGlobalWellOrder V} (ladder : ClosedLadder order) (top : Ordinal V)

noncomputable def chainObjectMaps {n : Nat} (levels : Fin (n + 1) → V) (graph : V) (sort : Fin (n + 1)) : V :=
  value (value (actions ladder top) (levels sort)) (chainTokenMaps (pool ladder top) levels graph sort)

theorem chain_comprehension {length : Nat} (levels : Fin (length + 2) → V)
    (bounded : ∀ i, levels i ∈ succ (top : V)) (proper : ∀ i, levels i ≠ 0)
    (increases : ∀ i : Fin (length + 1), levels i.castSucc ∈ levels i.succ)
    (candidate : Fin (length + 1)) {X support : V}
    (typed : X ⊆ value (types ladder top) (levels candidate.castSucc))
    (finite : InternallyFinite support)
    (supportType : support ⊆ tokens (pool ladder top) (levels (Fin.last (length + 1))))
    (stable : ∀ graph ∈ automorphisms (pool ladder top) (books ladder top) (levels (Fin.last (length + 1))),
      Fixes graph support → image (chainObjectMaps ladder top levels graph candidate.castSucc) X = X) :
    ∃ object ∈ value (types ladder top) (levels candidate.succ),
      objectExtension (pool ladder top) (books ladder top) (decoders ladder top)
        object (levels candidate.castSucc) = X := by
  let chain : ProperTypeChain (pool ladder top) levels :=
    ⟨fun i => ⟨index_in_pool ladder top (bounded i),top.succ.ordinal.of_mem (bounded i),proper i⟩,increases⟩
  induction candidate using Fin.reverseInduction generalizing X with
  | last =>
    have candidateMap : ∀ graph ∈ automorphisms (pool ladder top) (books ladder top)
        (levels (Fin.last (length + 1))),
        chainObjectMaps ladder top levels graph (Fin.last length).castSucc =
          value (value (maps ladder top (levels (Fin.last (length + 1)))) graph)
            (levels (Fin.last length).castSucc) := by
      intro graph graphIn
      simp only [chainObjectMaps,chainTokenMaps_castSucc,chainTokenMaps_last,maps,
        lowerFamilies_lookup graphIn (increases (Fin.last length)),
        lowerAction_proper (proper (Fin.last length).castSucc)]
    obtain ⟨object,objectIn,extension,_⟩ := comprehension ladder top
      (bounded (Fin.last (length + 1))) (proper (Fin.last (length + 1)))
      (increases (Fin.last length)) (by simpa only [typeAt_proper (proper (Fin.last length).castSucc)] using typed)
      finite supportType (fun graph graphIn fixed => by
        rw [← candidateMap graph graphIn]
        exact stable graph graphIn fixed)
    exact ⟨object,objectIn,extension⟩
  | cast candidate ih =>
    have imageType : singletonImage (levels candidate.castSucc.castSucc) X ⊆
        value (types ladder top) (levels candidate.succ.castSucc) := by
      intro object member
      obtain ⟨point,pointIn,rfl⟩ := mem_singletonImage.mp member
      exact singleton_mem ladder top (bounded candidate.succ.castSucc) (proper candidate.castSucc.castSucc)
        (increases candidate.castSucc) (typed point pointIn)
    have imageStable : ∀ graph ∈ automorphisms (pool ladder top) (books ladder top)
        (levels (Fin.last (length + 1))), Fixes graph support →
        image (chainObjectMaps ladder top levels graph candidate.succ.castSucc)
          (singletonImage (levels candidate.castSucc.castSucc) X) =
            singletonImage (levels candidate.castSucc.castSucc) X := by
      intro graph graphIn fixed
      have auto := chain.token_maps (ladder.closed top) graphIn
      have lowerPermutation := (ordinary ladder top (bounded candidate.castSucc.castSucc)
        (proper candidate.castSucc.castSucc)).action.permutations _ (auto candidate.castSucc.castSucc)
      have upperPermutation := (ordinary ladder top (bounded candidate.succ.castSucc)
        (proper candidate.succ.castSucc)).action.permutations _ (auto candidate.succ.castSucc)
      have commute := relationImage_replacement lowerPermutation.function (IsFunction.of_mem upperPermutation.function)
        (singletonObject (levels candidate.castSucc.castSucc))
        (singletonObject_at_defined (levels candidate.castSucc.castSucc)) (fun point pointIn target edge => by
          apply singleton_action_entry ladder top (bounded candidate.succ.castSucc)
            (proper candidate.castSucc.castSucc) (increases candidate.castSucc)
            (auto candidate.succ.castSucc) pointIn
          rw [← chainTokenMaps_adjacent (pool ladder top) levels graph candidate.castSucc.castSucc
            candidate.succ.castSucc (by rfl)]
          exact edge) typed
      change image (chainObjectMaps ladder top levels graph candidate.succ.castSucc)
        (singletonImage (levels candidate.castSucc.castSucc) X) =
          singletonImage (levels candidate.castSucc.castSucc)
            (image (chainObjectMaps ladder top levels graph candidate.castSucc.castSucc) X) at commute
      rw [commute]
      exact congrArg (singletonImage (levels candidate.castSucc.castSucc)) (stable graph graphIn fixed)
    obtain ⟨object,objectIn,extension⟩ := ih imageType imageStable
    exact singleton_lowering ladder top (bounded candidate.succ.succ) (increases candidate.succ)
      (increases candidate.castSucc) (proper candidate.castSucc.castSucc) typed objectIn extension

theorem typed_comprehension_unrestricted {length n : Nat} {sorts : Fin n → Fin (length + 2)}
    (levels : Fin (length + 2) → V)
    (bounded : ∀ i, levels i ∈ succ (top : V)) (proper : ∀ i, levels i ≠ 0)
    (increases : ∀ i : Fin (length + 1), levels i.castSucc ∈ levels i.succ)
    (candidate : Fin (length + 1))
    (formula : TypedFormula (Fin.cases candidate.castSucc sorts))
    (parameters : Fin n → V)
    (parameterType : ∀ i, parameters i ∈ value (types ladder top) (levels (sorts i))) :
    ∃ object ∈ value (types ladder top) (levels candidate.succ),
      ∀ x, x ∈ objectExtension (pool ladder top) (books ladder top) (decoders ladder top)
          object (levels candidate.castSucc) ↔
        x ∈ value (types ladder top) (levels candidate.castSucc) ∧
          formula.Holds (pool ladder top) (types ladder top) (books ladder top)
            (decoders ladder top) levels (x :> parameters) := by
  let chain : ProperTypeChain (pool ladder top) levels :=
    ⟨fun i => ⟨index_in_pool ladder top (bounded i),top.succ.ordinal.of_mem (bounded i),proper i⟩,increases⟩
  have objectPermutations : ∀ graph ∈ automorphisms (pool ladder top) (books ladder top)
      (levels (Fin.last (length + 1))), ∀ sort,
      Permutation (typeAt (pool ladder top) (types ladder top) (levels sort))
        (chainObjectMaps ladder top levels graph sort) := by
    intro graph graphIn
    exact typed_permutations_of_stages proper (fun i => ordinary ladder top (bounded i) (proper i))
      (chain.token_maps (ladder.closed top) graphIn)
  have objectMembership : ∀ graph ∈ automorphisms (pool ladder top) (books ladder top)
      (levels (Fin.last (length + 1))),
      PreservesTypedMembership (pool ladder top) (books ladder top) (decoders ladder top) levels
        (chainObjectMaps ladder top levels graph) := by
    intro graph graphIn
    exact preservesTypedMembership_of_stages (ladder.closed top) chain.indices
      (fun _ _ next => chain.next next) (raw_decoder ladder top)
      (fun i => lower_decoding ladder top (bounded i)) (fun i => lower_ordinary ladder top (bounded i))
      (fun i => ordinary ladder top (bounded i) (proper i))
      (chain.token_maps (ladder.closed top) graphIn) (chainTokenMaps_adjacent (pool ladder top) levels graph)
  obtain ⟨support,supportFinite,supportTyped,supports⟩ := parameter_support_union parameters
    (fun graph i => chainObjectMaps ladder top levels graph (sorts i)) (by
      intro i
      obtain ⟨points,finite,typed,supported⟩ :=
        (ordinary ladder top (bounded (sorts i)) (proper (sorts i))).support_exists (parameterType i)
      exact chain.raise_support (ladder.closed top) (sorts i) finite typed supported)
  obtain ⟨object,objectIn,extension⟩ := chain_comprehension ladder top levels bounded proper increases candidate
    (by
      simpa only [typeAt_proper (proper candidate.castSucc)] using
        (formula.definedSubset_typed (pool ladder top) (types ladder top) (books ladder top)
          (decoders ladder top) levels parameters))
    supportFinite supportTyped (fun graph graphIn fixed =>
      formula.definedSubset_image (objectPermutations graph graphIn) (objectMembership graph graphIn)
        parameters (supports graph graphIn fixed))
  refine ⟨object,objectIn,?_⟩
  intro x
  rw [extension]
  simpa only [typeAt_proper (proper candidate.castSucc)] using
    formula.mem_definedSubset (pool ladder top) (types ladder top) (books ladder top) (decoders ladder top)
      levels parameters x

end OpenTuring.SetTheory.Supported.Tower
