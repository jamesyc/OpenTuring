module
public import OpenTuring.SetTheory.Classes.ConstructibleOrder
public import OpenTuring.SetTheory.Classes.TransitiveClassStages

/-! The constructible host satisfies its own constructibility predicate.
The proof uses stage absoluteness for the transitive class, including all
of its internal ordinal parameters. -/
@[expose] public section

namespace OpenTuring.SetTheory.Classes

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
local notation "Point" => ConstructiblePoint (∅ : V)

local instance constructibleUniverseZF : Point↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := class_zf (∅ : V)

theorem constructible_universe (x : Point) : RelativeConstructible (∅ : Point) x := by
  have zero : (∅ : Point).val = (∅ : V) := TransitiveClass.empty_val
  have transitive : IsTransitive (∅ : Point).val := by
    rw [zero]
    exact inferInstance
  apply (TransitiveClass.constructible_iff (∅ : Point) transitive
    (ordinal_in_class (∅ : V)) x).mpr
  simpa only [zero] using x.property

end OpenTuring.SetTheory.Classes
