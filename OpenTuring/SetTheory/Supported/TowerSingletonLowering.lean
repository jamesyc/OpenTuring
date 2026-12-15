module
public import OpenTuring.SetTheory.Supported.TowerSingletons
public import OpenTuring.SetTheory.Supported.SingletonLoweringStability
public import OpenTuring.SetTheory.Graphs.EquivariantReplacement

/-! Singleton lowering in the actual constructed tower. A higher object
whose middle extension consists of singleton images yields an object at
the middle stage representing the original lower set. -/
@[expose] public section
namespace OpenTuring.SetTheory.Supported.Tower
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.Actions

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {order : DefinableGlobalWellOrder V} (ladder : ClosedLadder order) (top : Ordinal V)

theorem singleton_lowering {high middle low X object : V}
    (highIn : high ∈ succ (top : V)) (middleBelow : middle ∈ high) (lowBelow : low ∈ middle) (lowProper : low ≠ 0)
    (typed : X ⊆ value (types ladder top) low) (objectIn : object ∈ value (types ladder top) high)
    (extension : objectExtension (pool ladder top) (books ladder top) (decoders ladder top) object middle = singletonImage low X) :
    ∃ lowered ∈ value (types ladder top) middle,
      objectExtension (pool ladder top) (books ladder top) (decoders ladder top) lowered low = X := by
  have highProper : high ≠ 0 := fun zero => not_mem_empty (by simpa only [zero, zero_def] using middleBelow)
  have middleProper : middle ≠ 0 := fun zero => not_mem_empty (by simpa only [zero, zero_def] using lowBelow)
  have middleIn := top.succ.ordinal.toIsTransitive.transitive _ highIn _ middleBelow
  have highStage := ordinary ladder top highIn highProper
  have middleStage := ordinary ladder top middleIn middleProper
  obtain ⟨retained, support, finite, supportTyped, supported⟩ := highStage.supported object objectIn
  obtain ⟨fixed, fixedFinite, generated, _⟩ := tokenClosure_exists (ladder.closed top)
    (index_in_pool ladder top highIn) (books ladder top) finite supportTyped
  have fixedSupport : ObjectSupport (pool ladder top) (books ladder top) high (maps ladder top high) object fixed :=
    Supports.mono supported generated.2.1
  have extensionTyped : objectExtension (pool ladder top) (books ladder top) (decoders ladder top) object middle ⊆
      value (types ladder top) middle := by
    intro member memberIn
    rw [extension] at memberIn
    obtain ⟨point, pointIn, rfl⟩ := mem_singletonImage.mp memberIn
    exact singleton_mem ladder top middleIn lowProper lowBelow (typed point pointIn)
  have memberSupports : ∀ member ∈ objectExtension (pool ladder top) (books ladder top) (decoders ladder top) object middle,
      Preobject (pool ladder top) (types ladder top) middle member ∧ ∃ points marker,
        ClosedTokens (pool ladder top) (books ladder top) middle points ∧ InternallyFinite points ∧
        (∀ token ∈ points, Marked marker token) ∧
        ObjectSupport (pool ladder top) (books ladder top) middle (maps ladder top middle) member points := by
    intro member memberIn
    have formed := (middleStage.supported member (extensionTyped member memberIn)).1.1
    rw [extension] at memberIn
    obtain ⟨point, pointIn, rfl⟩ := mem_singletonImage.mp memberIn
    obtain ⟨points, closed, finite, marked, supports⟩ := singleton_marked_support ladder top middleIn lowProper lowBelow (typed point pointIn)
    exact ⟨formed, points, middle, closed, finite, marked, supports⟩
  have sliceStable := ObjectSupport.extension_slice_stable (ladder.closed top)
    (index_in_pool ladder top middleIn) (index_in_pool ladder top highIn) (top.succ.ordinal.of_mem highIn)
    middleProper middleBelow (lower_actions ladder top highIn) (alternates ladder top highIn)
    (lower_actions ladder top middleIn) middleStage.action (equations ladder top middleIn middleProper).actions
    retained.1 fixedSupport generated.1 fixedFinite extensionTyped memberSupports
  have typedAt : X ⊆ typeAt (pool ladder top) (types ladder top) low := by
    rw [typeAt_proper lowProper]
    exact typed
  have stable : ∀ graph ∈ automorphisms (pool ladder top) (books ladder top) middle,
      Fixes graph (lowerSupportSlice (pool ladder top) middle high fixed) →
      image (value (value (maps ladder top middle) graph) low) X = X := by
    intro graph graphIn fixedSlice
    have singletonStable := sliceStable graph graphIn fixedSlice
    change image (value (value (actions ladder top) middle) graph)
      (objectExtension (pool ladder top) (books ladder top) (decoders ladder top) object middle) =
      objectExtension (pool ladder top) (books ladder top) (decoders ladder top) object middle at singletonStable
    rw [extension] at singletonStable
    apply image_stable_of_replacement ((lower_actions ladder top middleIn).permutations graph graphIn low lowBelow).function
      (IsFunction.of_mem (middleStage.action.permutations graph graphIn).function)
      (singletonObject low) (singletonObject_at_defined low) (fun _ _ => singletonObject_injective) ?_ typedAt singletonStable
    intro point pointIn target edge
    have originalIn : point ∈ value (types ladder top) low := by simpa only [typeAt_proper lowProper] using pointIn
    rw [maps, lowerFamilies_lookup graphIn lowBelow, lowerAction_proper lowProper] at edge
    exact singleton_action_entry ladder top middleIn lowProper lowBelow graphIn originalIn edge
  obtain ⟨lowered, loweredIn, reads, _⟩ := comprehension ladder top middleIn middleProper lowBelow typedAt
    (lowerSupportSlice_finite middleBelow fixedFinite)
    (lowerSupportSlice_typed (pool ladder top) middle high fixed) stable
  exact ⟨lowered, loweredIn, reads⟩

end OpenTuring.SetTheory.Supported.Tower
