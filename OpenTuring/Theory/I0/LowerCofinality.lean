module
public import OpenTuring.Theory.I0.ClassMap
public import OpenTuring.Theory.I0.OrdinalAction
public import OpenTuring.SetTheory.Classes.RelativeConstructibleModel
public import OpenTuring.SetTheory.Classes.TransitiveClassRanks

/-! Cofinality of the lower restriction at a successor-closed height. -/
@[expose] public section

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory.Rank (cumulativeLevel cumulativeLevel_defines cumulativeLevel_mono mem_cumulativeLevel)

open OpenTuring.SetTheory.Classes (ConstructiblePoint class_zf)

namespace OpenTuring.Theory.I0

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Classes OpenTuring.SetTheory.Rank

attribute [local irreducible] MapAt

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

set_option maxHeartbeats 300000 in
theorem Witness.lower_map_cofinal {height κ lower X U graph : V} (w : Witness height κ lower X U graph)
    (closed : ∀ α < w.heightOrdinal.toOrdinal, α.succ < w.heightOrdinal.toOrdinal)
    {b : V} (hb : b ∈ lower) : ∃ a ∈ lower, ∃ y, MapAt X U a y ∧ b ∈ y := by
  let H := w.heightOrdinal.toOrdinal
  let : (ConstructiblePoint X)↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := class_zf X
  have base : RelativeConstructible X (cumulativeLevel H.val) := by
    apply class_mem (base_in_class X)
    rw [w.carrier]
    change cumulativeLevel H.val ∈ cumulativeLevel H.succ.val
    rw [OpenTuring.SetTheory.Rank.level_succ]
    exact mem_power_iff.mpr (fun _ h => h)
  have inside : b ∈ cumulativeLevel H.val := w.lowerLevel ▸ hb
  obtain ⟨β, hβ, fit⟩ := (mem_cumulativeLevel H).mp inside
  let α := (IsOrdinal.of_mem hβ).toOrdinal.succ
  have below : α < H := closed _ hβ
  let p : ConstructiblePoint X := ⟨α, ordinal_in_class X α⟩
  let a : ConstructiblePoint X := cumulativeLevel p
  have aEval : a.val = cumulativeLevel α.val :=
    TransitiveClass.cumulativeLevel_val H base (ordinal_in_class X) α (le_of_lt below)
  obtain ⟨z, ⟨ord, edge⟩, _⟩ := w.ordinal_image α
  let γ := ord.toOrdinal
  have γbelow : γ < H := (w.ordinal_lt_iff (α := α) (β := H) edge w.fixesHeight).mp below
  have jα : w.classMap p = (⟨γ, ordinal_in_class X γ⟩ : ConstructiblePoint X) :=
    Subtype.ext (w.classMap_value p edge)
  have image : w.classMap a = cumulativeLevel (w.classMap p) := by
    exact w.classMap_definable_function (f := fun v => cumulativeLevel (v 0))
      (cumulativeLevel_defines (V := ConstructiblePoint X)) ![p]
  have value : (w.classMap a).val = cumulativeLevel γ.val := by
    rw [image, jα]
    exact TransitiveClass.cumulativeLevel_val H base (ordinal_in_class X) γ (le_of_lt γbelow)
  refine ⟨a.val, ?_, (w.classMap a).val, w.classMap_at a, ?_⟩
  · rw [aEval, w.lowerLevel]
    exact (mem_cumulativeLevel H).mpr ⟨α.val, below, fun _ h => h⟩
  · rw [value]
    apply cumulativeLevel_mono (w.ordinal_le_image α γ edge)
    change b ∈ cumulativeLevel ((IsOrdinal.of_mem hβ).toOrdinal.succ : V)
    rw [OpenTuring.SetTheory.Rank.level_succ]
    exact mem_power_iff.mpr fit

end OpenTuring.Theory.I0
