module
import OpenTuring.SetTheory.Graphs.BoundedPreimage

set_option warningAsError true in
assert_not_imported OpenTuring.Theory.I0.Witness

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory OpenTuring.SetTheory

-- The operation works in a Z model and at an arbitrary carrier universe.
example {V : Type u} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]
    (domain graph target x : V) :
    x ∈ boundedPreimage domain graph target ↔
      x ∈ domain ∧ ∃ y ∈ target, (⟨x, y⟩ₖ : V) ∈ graph :=
  mem_boundedPreimage
