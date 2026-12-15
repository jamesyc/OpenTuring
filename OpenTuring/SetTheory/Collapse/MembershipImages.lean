module
public import OpenTuring.SetTheory.Collapse.Mostowski
public import OpenTuring.SetTheory.Graphs.FunctionFamilies

/-! Images of sets and ordinals under an internal membership collapse. -/
@[expose] public section

namespace OpenTuring.SetTheory.Collapse

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Graphs

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {source target graph : V}

namespace MostowskiCollapse

variable (collapse : MostowskiCollapse source (fun a b : V => a ∈ b) target graph)

include collapse

theorem value_entry {x : V} (inside : x ∈ source) : (⟨x, value graph x⟩ₖ : V) ∈ graph :=
  function_value_entry collapse.function inside

theorem value_inside {x : V} (inside : x ∈ source) : value graph x ∈ target :=
  (mem_of_mem_functions collapse.function (collapse.value_entry inside)).2

theorem value_eq_iff {x y : V} (xIn : x ∈ source) (yIn : y ∈ source) :
    value graph x = value graph y ↔ x = y :=
  (collapse.reflects x y _ _ (collapse.value_entry xIn) (collapse.value_entry yIn)).1.symm

theorem value_mem_iff {x y : V} (xIn : x ∈ source) (yIn : y ∈ source) :
    value graph x ∈ value graph y ↔ x ∈ y :=
  (collapse.reflects x y _ _ (collapse.value_entry xIn) (collapse.value_entry yIn)).2.symm

theorem members {x image : V} (entry : (⟨x, image⟩ₖ : V) ∈ graph) (y : V) :
    y ∈ image ↔ ∃ a ∈ source, a ∈ x ∧ (⟨a, y⟩ₖ : V) ∈ graph := by
  constructor
  · intro member
    have imageIn := (mem_of_mem_functions collapse.function entry).2
    have yIn := collapse.transitive.transitive image imageIn y member
    obtain ⟨a, edge⟩ := mem_range_iff.mp (collapse.onto.symm ▸ yIn)
    exact ⟨a, (mem_of_mem_functions collapse.function edge).1,
      (collapse.reflects a x y image edge entry).2.mpr member, edge⟩
  · rintro ⟨a, _, before, edge⟩
    exact (collapse.reflects a x y image edge entry).2.mp before

theorem value_members {x : V} (inside : x ∈ source) (y : V) :
    y ∈ value graph x ↔ ∃ a ∈ source, a ∈ x ∧ y = value graph a := by
  rw [collapse.members (collapse.value_entry inside)]
  let _ := IsFunction.of_mem collapse.function
  constructor
  · rintro ⟨a, aIn, before, edge⟩
    exact ⟨a, aIn, before, (value_of_entry edge).symm⟩
  · rintro ⟨a, aIn, before, rfl⟩
    exact ⟨a, aIn, before, collapse.value_entry aIn⟩

theorem transitive_value {x : V} (inside : x ∈ source) (transitive : IsTransitive x) :
    IsTransitive (value graph x) := by
  constructor
  intro y yIn z zIn
  obtain ⟨a, aIn, before, rfl⟩ := (collapse.value_members inside y).mp yIn
  obtain ⟨b, bIn, earlier, rfl⟩ := (collapse.value_members aIn z).mp zIn
  exact (collapse.value_members inside _).mpr
    ⟨b, bIn, transitive.transitive a before b earlier, rfl⟩

theorem ordinal_value {x : V} (inside : x ∈ source) (ordinal : IsOrdinal x) :
    IsOrdinal (value graph x) := by
  apply isOrdinal_iff.mpr
  refine ⟨collapse.transitive_value inside ordinal.toIsTransitive, ?_⟩
  intro y yIn z zIn
  obtain ⟨a, aIn, aX, rfl⟩ := (collapse.value_members inside y).mp yIn
  obtain ⟨b, bIn, bX, rfl⟩ := (collapse.value_members inside z).mp zIn
  rcases (isOrdinal_iff.mp ordinal).2 a aX b bX with before | same | after
  · exact .inl ((collapse.value_mem_iff aIn bIn).mpr before)
  · exact .inr (.inl (congrArg (value graph) same))
  · exact .inr (.inr ((collapse.value_mem_iff bIn aIn).mpr after))

theorem value_subset {x y : V} (xIn : x ∈ source) (yIn : y ∈ source) (included : x ⊆ y) :
    value graph x ⊆ value graph y := by
  intro z present
  obtain ⟨a, aIn, before, rfl⟩ := (collapse.value_members xIn z).mp present
  exact (collapse.value_members yIn _).mpr ⟨a, aIn, included a before, rfl⟩

theorem empty_value (inside : (∅ : V) ∈ source) : value graph (∅ : V) = ∅ := by
  apply mem_ext_iff.mpr
  intro y
  rw [collapse.value_members inside]
  simp

theorem singleton_value {x : V} (inside : x ∈ source) (single : ({x} : V) ∈ source) :
    value graph ({x} : V) = ({value graph x} : V) := by
  apply mem_ext_iff.mpr
  intro y
  rw [collapse.value_members single, mem_singleton_iff]
  constructor
  · rintro ⟨a, _, member, same⟩
    exact (mem_singleton_iff.mp member) ▸ same
  · rintro rfl
    exact ⟨x, inside, mem_singleton_iff.mpr rfl, rfl⟩

theorem successor_value {x : V} (inside : x ∈ source) (next : SetTheory.succ x ∈ source) :
    value graph (SetTheory.succ x) = SetTheory.succ (value graph x) := by
  apply mem_ext_iff.mpr
  intro y
  rw [collapse.value_members next, mem_succ_iff]
  constructor
  · rintro ⟨a, aIn, before, rfl⟩
    rcases mem_succ_iff.mp before with rfl | earlier
    · exact .inl rfl
    · exact .inr ((collapse.value_mem_iff aIn inside).mpr earlier)
  · rintro (rfl | earlier)
    · exact ⟨x, inside, mem_succ_self x, rfl⟩
    · obtain ⟨a, aIn, before, rfl⟩ := (collapse.value_members inside y).mp earlier
      exact ⟨a, aIn, mem_succ_iff.mpr (.inr before), rfl⟩

theorem member_restriction {x : V} (inside : x ∈ source) :
    graph ↾ (source ∩ x) ∈ (value graph x) ^ (source ∩ x) ∧
      range (graph ↾ (source ∩ x)) = value graph x := by
  have pairSpec (a y : V) : (⟨a, y⟩ₖ : V) ∈ graph ↾ (source ∩ x) ↔
      (⟨a, y⟩ₖ : V) ∈ graph ∧ a ∈ source ∩ x := kpair_mem_restrict_iff
  have function : graph ↾ (source ∩ x) ∈ (value graph x) ^ (source ∩ x) := by
    apply mem_function.intro
    · intro p present
      obtain ⟨a, y, rfl⟩ := IsFunction.mem_eq_kpair (hf := IsFunction.of_mem collapse.function)
        (restrict_subset graph (source ∩ x) p present)
      obtain ⟨edge, aIn⟩ := (pairSpec a y).mp present
      refine mem_prod_iff.mpr ⟨a, aIn, y, ?_, rfl⟩
      exact (collapse.members (collapse.value_entry inside) y).mpr
        ⟨a, (mem_inter_iff.mp aIn).1, (mem_inter_iff.mp aIn).2, edge⟩
    · intro a aIn
      obtain ⟨y, edge, unique⟩ := exists_unique_of_mem_function collapse.function a
        (mem_inter_iff.mp aIn).1
      exact ⟨y, (pairSpec a y).mpr ⟨edge, aIn⟩,
        fun z next => unique z ((pairSpec a z).mp next).1⟩
  refine ⟨function, mem_ext_iff.mpr fun y => ?_⟩
  rw [mem_range_iff, collapse.members (collapse.value_entry inside)]
  constructor
  · rintro ⟨a, edge⟩
    obtain ⟨original, aIn⟩ := (pairSpec a y).mp edge
    exact ⟨a, (mem_inter_iff.mp aIn).1, (mem_inter_iff.mp aIn).2, original⟩
  · rintro ⟨a, aIn, before, edge⟩
    exact ⟨a, (pairSpec a y).mpr ⟨edge, mem_inter_iff.mpr ⟨aIn, before⟩⟩⟩

end MostowskiCollapse
end OpenTuring.SetTheory.Collapse
