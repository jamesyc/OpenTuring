module
public import OpenTuring.Theory.I0.ClassMapCore
public import OpenTuring.Theory.I0.Iteration.Witness
public import OpenTuring.SetTheory.Classes.RelativeConstructibleReflection

public section

namespace OpenTuring.Theory.I0.Iteration

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Classes (ConstructiblePoint)

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Iteration uses the same chosen class map, not a second choice of images. -/
noncomputable abbrev Witness.classMap {height κ lower X U graph : V} (w : Witness height κ lower X U graph)
    (x : ConstructiblePoint X) : ConstructiblePoint X :=
  I0.Witness.classMap w x

theorem Witness.classMap_at {height κ lower X U graph : V} (w : Witness height κ lower X U graph)
    (x : ConstructiblePoint X) : MapAt X U x.val (w.classMap x).val :=
  I0.Witness.classMap_at w x

end OpenTuring.Theory.I0.Iteration
