module
public import OpenTuring.SetTheory.Classes.TransitiveClassStages
public import OpenTuring.SetTheory.Classes.Coded.HullAbsoluteness
public import OpenTuring.Theory.I0.Iteration.Hulls.FixedOrdinalSupports
public import OpenTuring.Theory.I0.Iteration.Hulls.FixedReflectingStages

public section

open OpenTuring.SetTheory.Classes (RelativeConstructible class_mem relativeConstructibleStage stage_in_class stages_subset)

open OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Classes (TransitiveClass)
open OpenTuring.SetTheory.Classes (ConstructiblePoint basePoint RelativeStage includeStage class_set_stage class_zf)

namespace OpenTuring.Theory.I0.Iteration

open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Coding.AssignmentCode (Domain)
open OpenTuring.FirstOrder.MembershipFragment (Formula)

open OpenTuring.SetTheory.RelativeHierarchy

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
local notation "E" => (fun (a b : V) => a ∈ b)

/-- A unique first-order definition over the constructible class is
read correctly in a hull at a common fixed reflecting stage. -/
theorem Witness.fixed_stage_hull_of_formula {height κ W X U graph history square : V}
    (w : Witness height κ W X U graph) (closed : OpenTuring.SetTheory.Rank.SuccClosed w.heightOrdinal.toOrdinal)
    (clock : CarrierRangeClock X) (pairs : square ∈ (X ×ˢ X) ^ X) (onto : range square = X ×ˢ X)
    (states : ∀ n ∈ (ω : V), IterationState height W X (znth history n)) {k : Nat}
    (φ : Formula (k + 1)) (p x : ConstructiblePoint X) :
    letI := class_zf X
    let C := basePoint X
    let D := insert p (insert C C)
    ∀ params : Fin k → Domain E D.val,
      (∀ y : ConstructiblePoint X, φ.eval ((· ∈ ·) : ConstructiblePoint X → ConstructiblePoint X → Prop) (Fin.cases y
        (fun i => ⟨(params i).val, class_mem D.property (params i).property⟩)) ↔ y = x) →
      ∃ δ : Ordinal V, CommonFixedOrdinal X history δ.val ∧
        x ∈ definableHull D (relativeConstructibleStage C (⟨δ,OpenTuring.SetTheory.Classes.ordinal_in_class X δ⟩ : ConstructiblePoint X)) := by
  letI := class_zf X
  let Point := ConstructiblePoint X
  let C := basePoint X
  let D := insert p (insert C C)
  dsimp only
  intro params unique
  let A := insert x.val D.val
  have present (a : V) (ha : a ∈ A) : RelativeConstructible X a := by
    rcases mem_insert.mp ha with same | inside
    · exact same.symm ▸ x.property
    · exact class_mem D.property inside
  obtain ⟨α, bounds⟩ := class_set_stage present
  obtain ⟨δ, beyond, fixed, reflects⟩ := w.reflecting_common_fixed_stage closed clock pairs onto states α φ
  let stage := relativeConstructibleStage X δ.val
  have within : A ⊆ stage := subset_trans bounds (stages_subset X (le_of_lt beyond))
  have parameters : D.val ⊆ stage := fun z hz => within z (mem_insert.mpr (.inr hz))
  have inside : x.val ∈ stage := within x.val (mem_insert.mpr (.inl rfl))
  have selected : x.val ∈ definableHull D.val stage := by
    apply mem_definableHull_of_formula parameters inside φ params
    intro y hy
    let env : Fin (k + 1) → RelativeStage X δ := Fin.cases ⟨y,hy⟩ (fun i => ⟨(params i).val, parameters _ (params i).property⟩)
    have assignments : includeStage X δ ∘ env = Fin.cases (⟨y,class_mem (stage_in_class X δ) hy⟩ : Point)
        (fun i => ⟨(params i).val, class_mem D.property (params i).property⟩) := by
      funext i
      cases i using Fin.cases <;> rfl
    have truth := reflects env
    rw [assignments] at truth
    exact truth.trans ((unique _).trans Subtype.ext_iff)
  have carrierTransitive : IsTransitive X := w.carrier.symm ▸ OpenTuring.SetTheory.Rank.level_transitive w.heightOrdinal.toOrdinal.succ
  let index : Point := ⟨δ,OpenTuring.SetTheory.Classes.ordinal_in_class X δ⟩
  let inner := relativeConstructibleStage C index
  have computes : inner.val = stage := TransitiveClass.stage_val_at_ambient_ordinal C carrierTransitive (OpenTuring.SetTheory.Classes.ordinal_in_class X) δ
  have membership : x.val ∈ (definableHull D inner).val := by
    rw [definableHull_val, computes]
    exact selected
  exact ⟨δ, ⟨δ.ordinal, fixed⟩, membership⟩

end OpenTuring.Theory.I0.Iteration
