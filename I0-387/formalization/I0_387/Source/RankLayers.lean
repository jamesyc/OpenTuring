module
public import I0_387.Source.RankGraph
public import OpenTuring.SetTheory.Classes.InternalGame

@[expose] public section
namespace I0_387.Source
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Classes.InternalGame OpenTuring.SetTheory.Choice

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
local notation "E" => (fun x y : V => x ∈ y)

def positionReading (d : V) : PositionReading V where
  read := graph E d
  definable := by unfold graph; definability
  mono := by
    rintro p q x y sub ⟨t, inside, entry⟩
    exact ⟨t, sub _ inside, entry⟩

theorem nativeGameLayers (dc : PointedDC V) {d seeds K : V}
    (atom : atomic E d K) (pred : predecessor E d seeds K) :
    Nonempty (GameLayers (positionReading d) d seeds) :=
  gameLayers_exists (positionReading d) dc atom pred

end I0_387.Source
