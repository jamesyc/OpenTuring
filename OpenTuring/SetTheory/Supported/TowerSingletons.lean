module
public import OpenTuring.SetTheory.Supported.Tower
public import OpenTuring.SetTheory.Supported.SingletonObjects
public import OpenTuring.SetTheory.Supported.SingletonLoweringGeometry

/-! Actual singleton objects in the constructed tower. Their supports
are raised from the source stage, and their finite dependency closures
carry the marker required by the singleton-lowering geometry. -/
@[expose] public section
namespace OpenTuring.SetTheory.Supported.Tower
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.Actions

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {order : DefinableGlobalWellOrder V} (ladder : ClosedLadder order) (top : Ordinal V)

theorem singleton_support {height old object support : V}
    (heightIn : height ∈ succ (top : V)) (oldProper : old ≠ 0) (below : old ∈ height)
    (objectIn : object ∈ value (types ladder top) old) (typed : support ⊆ tokens (pool ladder top) old)
    (supported : ObjectSupport (pool ladder top) (books ladder top) old (maps ladder top old) object support) :
    ObjectSupport (pool ladder top) (books ladder top) height (maps ladder top height)
      (singletonObject old object) (raiseSupport (pool ladder top) old height support) := by
  intro graph graphIn fixed
  have auto := (mem_automorphisms ..).mp graphIn
  have lowerAuto := auto.derivative (ladder.closed top) (index_in_pool ladder top heightIn)
    (top.succ.ordinal.of_mem heightIn) below
  have lowerIn := (mem_automorphisms ..).mpr lowerAuto
  have oldIn := top.succ.ordinal.toIsTransitive.transitive _ heightIn _ below
  have oldStage := ordinary ladder top oldIn oldProper
  have fixedObject := supported _ lowerIn ((fixes_derivative_iff typed).mpr fixed)
  have edge := oldStage.action_entries _ lowerIn object objectIn
  change (⟨object, movePreobject (value (maps ladder top old) (derivative (pool ladder top) old height graph)) object⟩ₖ : V) ∈ _ at edge
  rw [fixedObject] at edge
  have lowerEdge : (⟨object, object⟩ₖ : V) ∈ value (value (maps ladder top height) graph) old := by
    rw [maps, lowerFamilies_lookup graphIn below, lowerAction_proper oldProper]
    exact edge
  exact singletonObject_move (IsFunction.of_mem ((lower_actions ladder top heightIn).permutations graph graphIn old below).function) lowerEdge

theorem singleton_mem {height old object : V}
    (heightIn : height ∈ succ (top : V)) (oldProper : old ≠ 0) (below : old ∈ height)
    (objectIn : object ∈ value (types ladder top) old) :
    singletonObject old object ∈ value (types ladder top) height := by
  have heightProper : height ≠ 0 := fun zero => not_mem_empty (by simpa only [zero, zero_def] using below)
  have oldIn := top.succ.ordinal.toIsTransitive.transitive _ heightIn _ below
  obtain ⟨_, support, finite, typed, supported⟩ := (ordinary ladder top oldIn oldProper).supported object objectIn
  have originalTyped : object ∈ typeAt (pool ladder top) (types ladder top) old := by
    rw [typeAt_proper oldProper]
    exact objectIn
  have retained := Retained.singleton (ladder.closed top) (index_in_pool ladder top heightIn) below originalTyped
    (lower_codes ladder top heightIn) (lower_decoding ladder top heightIn)
  have formed : SupportedObject (pool ladder top) (types ladder top) (books ladder top) (decoders ladder top)
      height (maps ladder top height) (singletonObject old object) :=
    ⟨retained, raiseSupport (pool ladder top) old height support,
      raiseSupport_finite (ladder.closed top) (index_in_pool ladder top heightIn) (top.succ.ordinal.of_mem heightIn) below finite typed,
      raiseSupport_typed (ladder.closed top) (index_in_pool ladder top heightIn) (top.succ.ordinal.of_mem heightIn) below,
      singleton_support ladder top heightIn oldProper below objectIn typed supported⟩
  rw [(equations ladder top heightIn heightProper).types]
  have poolIn := ladder.level_in_next (le_refl top)
  exact formed.in_stage (ladder.closed top.succ) poolIn
    ((ladder.closed top.succ).transitive.transitive _ poolIn _ (index_in_pool ladder top heightIn))
    (lower_bounds ladder top heightIn)

theorem singleton_marked_support {height old object : V}
    (heightIn : height ∈ succ (top : V)) (oldProper : old ≠ 0) (below : old ∈ height)
    (objectIn : object ∈ value (types ladder top) old) :
    ∃ points, ClosedTokens (pool ladder top) (books ladder top) height points ∧ InternallyFinite points ∧
      (∀ token ∈ points, Marked height token) ∧
      ObjectSupport (pool ladder top) (books ladder top) height (maps ladder top height) (singletonObject old object) points := by
  have oldIn := top.succ.ordinal.toIsTransitive.transitive _ heightIn _ below
  obtain ⟨_, support, finite, typed, supported⟩ := (ordinary ladder top oldIn oldProper).supported object objectIn
  have raisedFinite := raiseSupport_finite (ladder.closed top) (index_in_pool ladder top heightIn)
    (top.succ.ordinal.of_mem heightIn) below finite typed
  have raisedTyped := raiseSupport_typed (points := support) (ladder.closed top) (index_in_pool ladder top heightIn)
    (top.succ.ordinal.of_mem heightIn) below
  obtain ⟨points, pointsFinite, generated, _⟩ := tokenClosure_exists (ladder.closed top) (index_in_pool ladder top heightIn)
    (books ladder top) raisedFinite raisedTyped
  refine ⟨points, generated.1, pointsFinite, ?_, ?_⟩
  · exact raised_closure_marked (ladder.closed top) (index_in_pool ladder top heightIn)
      (top.succ.ordinal.of_mem heightIn) oldProper below finite typed generated
  · exact Supports.mono (singleton_support ladder top heightIn oldProper below objectIn typed supported) generated.2.1

theorem singleton_action_entry {height old graph object target : V}
    (heightIn : height ∈ succ (top : V)) (oldProper : old ≠ 0) (below : old ∈ height)
    (graphIn : graph ∈ automorphisms (pool ladder top) (books ladder top) height)
    (objectIn : object ∈ value (types ladder top) old)
    (edge : (⟨object, target⟩ₖ : V) ∈ value (value (actions ladder top) old)
      (derivative (pool ladder top) old height graph)) :
    (⟨singletonObject old object, singletonObject old target⟩ₖ : V) ∈ value (value (actions ladder top) height) graph := by
  have heightProper : height ≠ 0 := fun zero => not_mem_empty (by simpa only [zero, zero_def] using below)
  have lowerEdge : (⟨object, target⟩ₖ : V) ∈ value (value (maps ladder top height) graph) old := by
    rw [maps, lowerFamilies_lookup graphIn below, lowerAction_proper oldProper]
    exact edge
  have image := singletonObject_move (IsFunction.of_mem ((lower_actions ladder top heightIn).permutations graph graphIn old below).function) lowerEdge
  have result := (ordinary ladder top heightIn heightProper).action_entries graph graphIn _
    (singleton_mem ladder top heightIn oldProper below objectIn)
  change (⟨singletonObject old object, movePreobject (value (maps ladder top height) graph) (singletonObject old object)⟩ₖ : V) ∈ _ at result
  rw [image] at result
  exact result

end OpenTuring.SetTheory.Supported.Tower
