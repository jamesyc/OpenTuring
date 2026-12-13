module
import OpenTuring.SetTheory.Classes.InternalGame

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Classes.InternalGame

example {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    {G : PositionReading V} {d seeds n p : V} (layers : GameLayers G d seeds)
    (point : ∃ x, x ∈ d) (hn : n ∈ (ω : V)) (hp : p ∈ znth layers.sequence n) :
    AtomicPosition G d p :=
  layers.atomic_at point n hn p hp
