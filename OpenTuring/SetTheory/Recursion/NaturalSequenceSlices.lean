module
public import OpenTuring.SetTheory.Recursion.NaturalWindowAvailability
public import OpenTuring.SetTheory.Order.OrdinalSampleEnumeration
public import OpenTuring.SetTheory.Graphs.FunctionGraphValues

/-! Consecutive slices of represented internally finite sequences.
Replacement constructs the actual slice graph. Increasing enumerations
and translated full-window agreement are proved for arbitrary internal
natural offsets and lengths. -/
@[expose] public section
namespace OpenTuring.SetTheory.Recursion.NaturalSequence
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.Order
open OpenTuring.OmegaInterpretation (arithmeticTranslation projectOmega model_mem_omega lt_iff_mem val_add)
open scoped FFL.FirstOrder.Arithmetic

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
local notation "N" => arithmeticTranslation.Model V
attribute [local irreducible] arithmeticTranslation

noncomputable def slice (sequence start count : V) : V :=
  functionGraphOver count (fun index => znth sequence (OpenTuring.OmegaInterpretation.add start index))
    (by definability)

theorem slice_entry (sequence start count index object : V) :
    (⟨index,object⟩ₖ : V) ∈ slice sequence start count ↔
      index ∈ count ∧ object = znth sequence (OpenTuring.OmegaInterpretation.add start index) :=
  functionGraphOver_apply ..

theorem slice_defined : ℒₛₑₜ-function₃[V] (slice : V → V → V → V) := by
  have encoded : ℒₛₑₜ-relation₄[V] (fun output sequence start count =>
      ∀ entry, entry ∈ output ↔ ∃ index ∈ count,
        entry = (⟨index,znth sequence (OpenTuring.OmegaInterpretation.add start index)⟩ₖ : V)) := by
    definability
  apply encoded.of_iff
  intro inputs
  change inputs 0 = slice (inputs 1) (inputs 2) (inputs 3) ↔ _
  exact mem_ext_iff.trans (by simp only [slice,mem_functionGraphOver])

theorem slice_domain (sequence start count : V) : domain (slice sequence start count) = count := by
  apply mem_ext_iff.mpr
  intro index
  rw [mem_domain_iff]
  simp only [slice_entry,exists_eq_right]

theorem slice_seq (sequence start : V) {count : V} (ordinal : IsOrdinal count) :
    Seq (slice sequence start count) :=
  ⟨functionGraphOver_isFunction _ _ _,count,slice_domain sequence start count,ordinal⟩

theorem slice_length (sequence start : V) {count : V} (ordinal : IsOrdinal count) :
    lh (slice sequence start count) = count :=
  (slice_seq sequence start ordinal).lh_eq_of (slice_domain sequence start count)

theorem slice_nth (sequence start : V) {count index : V} (ordinal : IsOrdinal count) (inside : index ∈ count) :
    znth (slice sequence start count) index = znth sequence (OpenTuring.OmegaInterpretation.add start index) :=
  (slice_seq sequence start ordinal).znth_eq_of_mem ((slice_entry sequence start count index _).mpr ⟨inside,rfl⟩)

theorem slice_natural_nth (sequence : V) (start count index : N) (inside : index < count) :
    znth (slice sequence start.val count.val) index.val = znth sequence (start+index).val := by
  simpa only [val_add] using slice_nth sequence start.val (IsOrdinal.nat (model_mem_omega count))
    ((lt_iff_mem index count).mp inside)

theorem add_left_strict (start : N) {first second : N} (smaller : first < second) :
    start+first < start+second := by
  simpa only [add_comm] using Arithmetic.add_lt_add first second start smaller

theorem offset_inside (start count total : N) (fits : start+count ≤ total)
    {index : V} (inside : index ∈ count.val) :
    OpenTuring.OmegaInterpretation.add start.val index ∈ total.val := by
  have natural : index ∈ (ω : V) := IsTransitive.ω.mem_trans inside (model_mem_omega count)
  have small : projectOmega index < count := (lt_iff_mem _ _).mpr
    (by simpa only [Omega.project_value_of_mem natural] using inside)
  have shifted := (lt_iff_mem _ _).mp ((add_left_strict start small).trans_le fits)
  simpa only [val_add,Omega.project_value_of_mem natural] using shifted

theorem slice_range_subset {total : N} {sample sequence : V}
    (enumeration : OrdinalSample.Enumerates total.val sample sequence) (start count : N)
    (fits : start+count ≤ total) : range (slice sequence start.val count.val) ⊆ sample := by
  intro object member
  obtain ⟨index,edge⟩ := mem_range_iff.mp member
  obtain ⟨inside,rfl⟩ := (slice_entry sequence start.val count.val index object).mp edge
  exact enumeration.value_mem (offset_inside start count total fits inside)

theorem slice_enumerates {total : N} {sample sequence : V}
    (enumeration : OrdinalSample.Enumerates total.val sample sequence) (start count : N)
    (fits : start+count ≤ total) :
    OrdinalSample.Enumerates count.val (range (slice sequence start.val count.val))
      (slice sequence start.val count.val) := by
  have countOrdinal := IsOrdinal.nat (model_mem_omega count)
  refine ⟨slice_seq sequence start.val countOrdinal,slice_length sequence start.val countOrdinal,rfl,
    fun object member => enumeration.ordinals object (slice_range_subset enumeration start count fits object member),?_⟩
  intro first firstIn second secondIn
  rw [slice_nth sequence start.val countOrdinal firstIn,slice_nth sequence start.val countOrdinal secondIn]
  have firstNatural := IsTransitive.ω.mem_trans firstIn (model_mem_omega count)
  have secondNatural := IsTransitive.ω.mem_trans secondIn (model_mem_omega count)
  have reflects := enumeration.increasing _ (offset_inside start count total fits firstIn)
    _ (offset_inside start count total fits secondIn)
  apply Iff.trans ?_ reflects
  have arithmetic : projectOmega first < projectOmega second ↔
      start+projectOmega first < start+projectOmega second := by
    constructor
    · exact add_left_strict start
    · intro before
      exact lt_of_add_lt_add_right (by simpa only [add_comm] using before)
  simpa only [lt_iff_mem,val_add,Omega.project_value_of_mem firstNatural,
    Omega.project_value_of_mem secondNatural] using arithmetic

theorem slice_agrees (sequence : V) (total start count radius center : N)
    (length : lh sequence = total.val) (fits : start+count ≤ total)
    (space : radius ≤ center) (endpoint : center+radius < count) :
    NaturalWindows.Agree sequence (slice sequence start.val count.val) radius (start+center) center := by
  have slicedLength := slice_length sequence start.val (IsOrdinal.nat (model_mem_omega count))
  have fullEndpoint : start+center+radius < total := by
    simpa only [add_assoc] using (add_left_strict start endpoint).trans_le fits
  refine ⟨length.symm ▸ model_mem_omega total,slicedLength.symm ▸ model_mem_omega count,
    space.trans (by simp),space,length.symm ▸ (lt_iff_mem _ _).mp fullEndpoint,
    slicedLength.symm ▸ (lt_iff_mem _ _).mp endpoint,?_⟩
  intro source target inside aligned
  have targetNear := NaturalWindows.within_aligned inside aligned
  have targetIn : target < count := targetNear.1.trans_lt endpoint
  have sourceEq : source = start+target := by
    apply add_right_cancel (b := center)
    calc
      source+center = target+(start+center) := aligned
      _ = (start+target)+center := by ac_rfl
  rw [sourceEq]
  exact (slice_natural_nth sequence start count target targetIn).symm

end OpenTuring.SetTheory.Recursion.NaturalSequence
