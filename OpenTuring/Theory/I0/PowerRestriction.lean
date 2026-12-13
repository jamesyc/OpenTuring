module
public import OpenTuring.Theory.I0.ClassMap
public import OpenTuring.Theory.I0.StageRestriction

/-! The restriction to the class powerset of the fixed carrier. -/
@[expose] public section

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory.Rank (cumulativeLevel_mono)

open OpenTuring.SetTheory.Classes (ConstructiblePoint class_zf TransitiveClass)

namespace OpenTuring.Theory.I0

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Classes OpenTuring.SetTheory.Rank

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

attribute [local irreducible] MapAt

theorem Witness.fixes_class_power {height κ lower X U graph : V} (w : Witness height κ lower X U graph) :
    letI := class_zf X
    let C : ConstructiblePoint X := ⟨X, base_in_class X⟩
    MapAt X U (℘ C).val (℘ C).val := by
  let := class_zf X
  let C : ConstructiblePoint X := ⟨X, base_in_class X⟩
  let P := ℘ C
  have fixes : w.classMap C = C := Subtype.ext (w.classMap_value C w.fixesCarrier)
  have before : power.dfn.Evalb ![P, C] := (power.defined.iff ![P, C]).mpr rfl
  have current := (w.classMap_elementary power.dfn ![P, C]).mp before
  have vector : w.classMap ∘ (![P,C] : Fin 2 → ConstructiblePoint X) = ![w.classMap P, C] := by
    simp [Function.comp_def, Matrix.comp_vecCons', Matrix.vec_single_eq_const, fixes]
  rw [vector] at current
  have same : w.classMap P = P := (power.defined.iff ![w.classMap P, C]).mp current
  simpa only [same] using w.classMap_at P

/-- The ambient model has a coded elementary map on the class's
powerset of the carrier at any witness height. -/
theorem Witness.restricts_class_power {height κ lower X U graph : V} (w : Witness height κ lower X U graph) :
    letI := class_zf X
    let C : ConstructiblePoint X := ⟨X, base_in_class X⟩
    let D := (℘ C).val
    ∃ g, Restricts X U D D g ∧ PreservesSatisfaction D D g ∧ κ ∈ D ∧ ⟨κ, κ⟩ₖ ∉ g := by
  let := class_zf X
  let C : ConstructiblePoint X := ⟨X, base_in_class X⟩
  let P := ℘ C
  have carrierTransitive : IsTransitive X := w.carrier.symm ▸ OpenTuring.SetTheory.Rank.level_transitive w.heightOrdinal.toOrdinal.succ
  obtain ⟨g, restricts, preserves⟩ :=
    w.restricts_fixed_transitive P.property (TransitiveClass.power_transitive C carrierTransitive) w.fixes_class_power
  have inX : κ ∈ X := w.carrier.symm ▸
    cumulativeLevel_mono (le_of_lt w.heightOrdinal.toOrdinal.lt_succ) κ
      (w.lowerLevel ▸ w.moves_lower.1)
  have inside : κ ∈ P.val :=
    (TransitiveClass.power_mem_iff C κ).mpr ⟨carrierTransitive.transitive κ inX, class_mem C.property inX⟩
  exact ⟨g, restricts, preserves, inside, fun edge => w.movesCritical ((restricts.map_iff inside).mpr edge)⟩

end OpenTuring.Theory.I0
