module

public import Mathlib.Logic.Relation

/-! Transport finite rewrite chains along an encoding. -/

@[expose] public section

namespace OpenTuring.Search

open Relation (ReflTransGen)

theorem encoded_chain_sound {α : Type u} {β : Type v} (encode : α → β)
    {step : β → β → Prop} {derives : α → α → Prop}
    (refl : ∀ t, derives t t)
    (trans : ∀ {r s t}, derives r s → derives s t → derives r t)
    (sound : ∀ s {next}, step (encode s) next → ∃ t, encode t = next ∧ derives s t)
    {s : α} {next : β} (chain : ReflTransGen step (encode s) next) :
    ∃ t, encode t = next ∧ derives s t := by
  induction chain with
  | refl => exact ⟨s, rfl, refl s⟩
  | tail _ edge ih =>
    obtain ⟨t, rfl, ht⟩ := ih
    obtain ⟨u, code, hu⟩ := sound t edge
    exact ⟨u, code, trans ht hu⟩

/-- Single-trial soundness and encoding of derivations give an exact theorem
at encoded endpoints when the encoding is injective. -/
theorem encoded_chain_iff {α : Type u} {β : Type v} (encode : α → β)
    (injective : Function.Injective encode) {step : β → β → Prop} {derives : α → α → Prop}
    (refl : ∀ t, derives t t)
    (trans : ∀ {r s t}, derives r s → derives s t → derives r t)
    (sound : ∀ s {next}, step (encode s) next → ∃ t, encode t = next ∧ derives s t)
    (complete : ∀ {s t}, derives s t → ReflTransGen step (encode s) (encode t))
    (s t : α) : ReflTransGen step (encode s) (encode t) ↔ derives s t := by
  constructor
  · intro chain
    obtain ⟨u, code, derived⟩ := encoded_chain_sound encode refl trans sound chain
    exact injective code ▸ derived
  · exact complete

end OpenTuring.Search
