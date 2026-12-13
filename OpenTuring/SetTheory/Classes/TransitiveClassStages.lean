module
public import OpenTuring.SetTheory.Classes.TransitiveClassGraphs
public import OpenTuring.SetTheory.Classes.EndEmbeddingStages

/-! Absoluteness of membership in the relative constructible universe
for a transitive class containing every ordinal of the ambient model. -/
public section

open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory.Coding.FormulaWords
namespace OpenTuring.SetTheory.Classes.TransitiveClass

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {P : V → Prop} [TransitiveClass P] [Nonempty (Subtype P)] [(Subtype P)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
local notation "Point" => Subtype P

theorem stage_val (X : Point) (transitive : IsTransitive X.val) (a : Point) (ordinal : IsOrdinal a) :
    (relativeConstructibleStage X a).val = relativeConstructibleStage X.val a.val :=
  inclusion.map_relative_stage X ((transitive_iff X).mpr transitive) ordinal.toOrdinal

/-- Read a stage at an ambient ordinal represented in the transitive class. -/
theorem stage_val_at_ambient_ordinal (X : Point) (transitive : IsTransitive X.val)
    (ordinals : ∀ a : Ordinal V, P a.val) (a : Ordinal V) :
    (relativeConstructibleStage X (⟨a, ordinals a⟩ : Point)).val =
      relativeConstructibleStage X.val a.val :=
  stage_val X transitive ⟨a, ordinals a⟩ ((ordinal_iff _).mpr a.ordinal)

theorem constructible_image (X : Point) (transitive : IsTransitive X.val)
    (ordinals : ∀ a : Ordinal V, P a.val) (z : V) :
    RelativeConstructible X.val z ↔ ∃ a : Point, RelativeConstructible X a ∧ z = a.val :=
  inclusion.constructible_image ((transitive_iff X).mpr transitive)
    (fun a => ⟨((ordinal_iff (⟨a.val, ordinals a⟩ : Point)).mpr a.ordinal).toOrdinal, rfl⟩) z

theorem constructible_iff (X : Point) (transitive : IsTransitive X.val) (ordinals : ∀ a : Ordinal V, P a.val)
    (a : Point) : RelativeConstructible X a ↔ RelativeConstructible X.val a.val := by
  rw [constructible_image X transitive ordinals]
  exact ⟨fun h => ⟨a, h, rfl⟩, fun ⟨b, h, eq⟩ => (Subtype.ext eq : a = b).symm ▸ h⟩

theorem contains_constructible (X : Point) (transitive : IsTransitive X.val) (ordinals : ∀ a : Ordinal V, P a.val)
    {z : V} (formed : RelativeConstructible X.val z) : P z := by
  obtain ⟨a, _, rfl⟩ := (constructible_image X transitive ordinals z).mp formed
  exact a.property

end OpenTuring.SetTheory.Classes.TransitiveClass
