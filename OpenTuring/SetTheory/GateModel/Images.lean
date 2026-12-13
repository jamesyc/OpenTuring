module
public import OpenTuring.SetTheory.GateModel.WellFounded

/-! Definable restrictions and images before passing to the well-founded part. -/
@[expose] public section
namespace OpenTuring.GateModel
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
variable {V : Type} [SetStructure V] [ZFWithoutFoundationWithTransitiveSupersets V]

noncomputable def boundedTrace (bound : V) {P : V → V → Prop} (defP : ℒₛₑₜ-relation P)
    (a : V) : V :=
  (ZFWithoutFoundationWithTransitiveSupersets.sep (P a) (by definability) bound).choose

theorem mem_boundedTrace (bound : V) {P : V → V → Prop} (defP : ℒₛₑₜ-relation P)
    (a z : V) : z ∈ boundedTrace bound defP a ↔ z ∈ bound ∧ P a z :=
  (ZFWithoutFoundationWithTransitiveSupersets.sep (P a) (by definability) bound).choose_spec z

theorem boundedTrace_definable (bound : V) {P : V → V → Prop} (defP : ℒₛₑₜ-relation P) :
    ℒₛₑₜ-function₁[V] (boundedTrace bound defP) := by
  have spec : ℒₛₑₜ-relation (fun t a : V => ∀ z, z ∈ t ↔ z ∈ bound ∧ P a z) := by definability
  exact Language.Definable.of_iff spec fun v =>
    ⟨fun h z => h.symm ▸ mem_boundedTrace _ defP _ z,
      fun h => ZFWithoutFoundationWithTransitiveSupersets.ext _ _ fun z => (h z).trans (mem_boundedTrace _ defP _ z).symm⟩

noncomputable def image {f : V → V} (df : ℒₛₑₜ-function₁[V] f) (a : V) : V :=
  (ZFWithoutFoundationWithTransitiveSupersets.repl (fun x y => y = f x) (by definability)
    (fun _ _ _ h k => h.trans k.symm) a).choose

theorem mem_image {f : V → V} (df : ℒₛₑₜ-function₁[V] f) (a y : V) :
    y ∈ image df a ↔ ∃ x ∈ a, y = f x :=
  (ZFWithoutFoundationWithTransitiveSupersets.repl (fun x y => y = f x) (by definability)
    (fun _ _ _ h k => h.trans k.symm) a).choose_spec y

theorem image_definable {f : V → V} (df : ℒₛₑₜ-function₁[V] f) :
    ℒₛₑₜ-function₁[V] (image df) := by
  have spec : ℒₛₑₜ-relation (fun t a : V => ∀ y, y ∈ t ↔ ∃ x ∈ a, y = f x) := by definability
  exact Language.Definable.of_iff spec fun v =>
    ⟨fun h z => h.symm ▸ mem_image df _ z,
      fun h => ZFWithoutFoundationWithTransitiveSupersets.ext _ _ fun z => (h z).trans (mem_image df _ z).symm⟩

end OpenTuring.GateModel
