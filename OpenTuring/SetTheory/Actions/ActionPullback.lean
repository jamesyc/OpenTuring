module
public import OpenTuring.SetTheory.Actions.GroupActions

/-! Pulling a group action back along a represented group homomorphism.
The homomorphism is used through its actual identity and composition laws. -/
@[expose] public section
namespace OpenTuring.SetTheory.Actions
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]

theorem GroupAction.pullback {carrier family lowerCarrier lowerFamily : V}
    {domain : V → Prop} {act : V → V → V}
    (action : GroupAction lowerCarrier lowerFamily domain act) (map : V → V)
    (maps : ∀ graph ∈ family, map graph ∈ lowerFamily)
    (identity : map (SetTheory.identity carrier) = SetTheory.identity lowerCarrier)
    (compose : ∀ first ∈ family, ∀ second ∈ family,
      map (SetTheory.compose first second) = SetTheory.compose (map first) (map second)) :
    GroupAction carrier family domain (fun graph object => act (map graph) object) where
  preserves graph member object typed := action.preserves _ (maps graph member) object typed
  identity object typed := by rw [identity, action.identity object typed]
  compose first firstIn second secondIn object typed := by
    rw [compose first firstIn second secondIn, action.compose _ (maps first firstIn) _ (maps second secondIn) object typed]

end OpenTuring.SetTheory.Actions
