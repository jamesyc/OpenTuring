module
public import OpenTuring.SetTheory.Recursion.NaturalWindows

/-! Affine radii for local evaluation over the host's omega. A decrease in
an internal code pays for one fixed displacement bound. This arithmetic
calculation is valid for nonstandard codes as well as standard numerals. -/
@[expose] public section
namespace OpenTuring.SetTheory.Recursion.LocalWindows
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.OmegaInterpretation (arithmeticTranslation projectOmega model_mem_omega lt_iff_mem)
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
local notation "N" => arithmeticTranslation.Model V
attribute [local irreducible] arithmeticTranslation

noncomputable def radius (width : Nat) (code : N) : N := (width : N)*code+(width : N)

theorem radius_defined (width : Nat) : ℒₛₑₜ-function₁[V]
    (fun code => (radius width (projectOmega code)).val) := by
  apply Omega.liftFunction_defined (f := fun inputs : Fin 1 → N => radius width (inputs 0))
  apply Omega.arithmetic_definable
  unfold radius
  definability

theorem base_le_radius (width : Nat) (code : N) : (width : N) ≤ radius width code := by
  unfold radius
  simp

theorem radius_mono (width : Nat) {first second : N} (bound : first ≤ second) :
    radius width first ≤ radius width second := by
  have multiplied : (width : N)*first ≤ (width : N)*second := by
    simpa only [mul_comm] using _root_.mul_le_mul_left bound (width : N)
  exact NaturalWindows.add_on_right multiplied _

theorem child_radius {width : Nat} {child parent : N} (smaller : child < parent) :
    radius width child+(width : N) ≤ radius width parent := by
  have next : child+1 ≤ parent := Arithmetic.succ_le_iff_lt.mpr smaller
  have multiplied : (width : N)*(child+1) ≤ (width : N)*parent := by
    simpa only [mul_comm] using _root_.mul_le_mul_left next (width : N)
  simpa only [radius,mul_add,mul_one,add_assoc] using NaturalWindows.add_on_right multiplied (width : N)

theorem shifted_radius {width : Nat} {child parent : N} {offset : Int}
    (smaller : child < parent) (bounded : offset.natAbs ≤ width) :
    radius width child+(offset.natAbs : N) ≤ radius width parent :=
  (NaturalWindows.add_on_left (Nat.cast_le.mpr bounded) (radius width child)).trans (child_radius smaller)

def Related (width : Nat) (left right code center other : V) : Prop :=
  code ∈ (ω : V) ∧ center ∈ (ω : V) ∧ other ∈ (ω : V) ∧
    NaturalWindows.Agree left right (radius width (projectOmega code))
      (projectOmega center) (projectOmega other)

theorem related_defined (width : Nat) (left right : V) :
    ℒₛₑₜ-relation₃[V] (Related width left right) := by
  unfold Related
  apply Language.Definable.and (by definability)
  apply Language.Definable.and (by definability)
  apply Language.Definable.and (by definability)
  have defined := Language.DefinableRel₃.comp (hP := NaturalWindows.agree_defined left right)
    (Language.DefinableFunction₁.comp (hF := radius_defined width) (Language.DefinableFunction.projection (0 : Fin 3)))
    (Language.DefinableFunction.projection 1) (Language.DefinableFunction.projection 2)
  exact defined.of_iff fun inputs => by simp only [Omega.project_value]

theorem Related.centers {width : Nat} {left right code center other : V}
    (related : Related width left right code center other) :
    znth left center = znth right other := by
  simpa only [Omega.project_value_of_mem related.2.1,Omega.project_value_of_mem related.2.2.1] using
    related.2.2.2.centers

theorem Related.positions {width : Nat} {left right code center other : V}
    (related : Related width left right code center other) :
    center ∈ lh left ∧ other ∈ lh right := by
  have leftMem := related.2.2.2.left_mem (point := projectOmega center) (by simp)
  have rightMem := related.2.2.2.right_mem (point := projectOmega other) (by simp)
  simpa only [Omega.project_value_of_mem related.2.1,Omega.project_value_of_mem related.2.2.1] using
    And.intro leftMem rightMem

theorem Related.entries {width : Nat} {left right code center other : V}
    (related : Related width left right code center other) {offset : Int}
    (bounded : offset.natAbs ≤ width) :
    NaturalOffsets.shift offset center ∈ lh left ∧ NaturalOffsets.shift offset other ∈ lh right ∧
      znth left (NaturalOffsets.shift offset center) = znth right (NaturalOffsets.shift offset other) := by
  have magnitude : (offset.natAbs : N) ≤ radius width (projectOmega code) :=
    (Nat.cast_le.mpr bounded).trans (base_le_radius width _)
  simpa only [Omega.project_value_of_mem related.2.1,Omega.project_value_of_mem related.2.2.1] using
    related.2.2.2.shift_entries magnitude

theorem Related.shifted {width : Nat} {left right code center other child : V}
    (related : Related width left right code center other) (before : child ∈ code)
    {offset : Int} (bounded : offset.natAbs ≤ width) :
    Related width left right child (NaturalOffsets.shift offset center) (NaturalOffsets.shift offset other) := by
  have childNatural : child ∈ (ω : V) :=
    (show IsTransitive (ω : V) from inferInstance).mem_trans before related.1
  have smaller : projectOmega child < projectOmega code := by
    apply (lt_iff_mem _ _).mpr
    simpa only [Omega.project_value_of_mem childNatural,Omega.project_value_of_mem related.1] using before
  have magnitude : (offset.natAbs : N) ≤ radius width (projectOmega code) :=
    (Nat.cast_le.mpr bounded).trans (base_le_radius width _)
  have leftAllowed := NaturalOffsets.permitted_of_radius magnitude related.2.2.2.leftSpace
  have rightAllowed := NaturalOffsets.permitted_of_radius magnitude related.2.2.2.rightSpace
  have leftShift : NaturalOffsets.shift offset center = (NaturalOffsets.move offset (projectOmega center)).val := by
    simpa only [Omega.project_value_of_mem related.2.1] using
      NaturalOffsets.shift_value offset (projectOmega center) leftAllowed
  have rightShift : NaturalOffsets.shift offset other = (NaturalOffsets.move offset (projectOmega other)).val := by
    simpa only [Omega.project_value_of_mem related.2.2.1] using
      NaturalOffsets.shift_value offset (projectOmega other) rightAllowed
  rw [leftShift,rightShift]
  refine ⟨childNatural,model_mem_omega _,model_mem_omega _,?_⟩
  simpa only [Omega.project_value] using related.2.2.2.shifted (shifted_radius smaller bounded)

end OpenTuring.SetTheory.Recursion.LocalWindows
