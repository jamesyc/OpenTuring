module
public import OpenTuring.SetTheory.Classes.Coded.CondensationDefImage
public import OpenTuring.SetTheory.Order.LimitOrdinals

/-! Internal ordinal induction identifies the image of each
constructible stage whose index belongs to the constructed hull. -/
@[expose] public section

namespace OpenTuring.SetTheory.Classes.CondensationHull

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Collapse OpenTuring.SetTheory.Order
open OpenTuring.SetTheory.Graphs

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {hull target graph : V} (closed : CondensationHull hull)
variable (collapse : MostowskiCollapse hull (fun a b : V => a ∈ b) target graph)

include closed collapse

theorem image_limit {a : V} (aIn : a ∈ hull) (ordinal : IsOrdinal a)
    (nonzero : a ≠ ∅) (limit : a ≠ SetTheory.succ (⋃ˢ a)) :
    value graph a ≠ ∅ ∧ value graph a ≠ SetTheory.succ (⋃ˢ (value graph a)) := by
  let _ := ordinal
  have populated : IsNonempty a := (eq_empty_or_isNonempty a).resolve_left nonzero
  have first : (∅ : V) ∈ a := IsOrdinal.empty_mem_iff_nonempty.mpr populated
  have imageFirst := (collapse.value_mem_iff closed.empty aIn).mpr first
  rw [collapse.empty_value closed.empty] at imageFirst
  refine ⟨fun same => not_mem_empty (same ▸ imageFirst), not_successor_of_closed ?_⟩
  intro y yIn
  obtain ⟨b, bIn, before, rfl⟩ := (collapse.value_members aIn y).mp yIn
  have imageNext := (collapse.value_mem_iff (closed.successor bIn) aIn).mpr
    (successor_mem_of_limit ordinal limit before)
  exact collapse.successor_value bIn (closed.successor bIn) ▸ imageNext

omit closed collapse in
private theorem stageImage_defined :
    ℒₛₑₜ-predicate[V] (fun a => a ∈ hull →
      value graph (relativeConstructibleStage (∅ : V) a) =
        relativeConstructibleStage (∅ : V) (value graph a)) := by
  have stages := (relativeConstructibleStage_defines (V := V)).to_definable
  definability

theorem stage_image (a : Ordinal V) (aIn : (a : V) ∈ hull) :
    value graph (relativeConstructibleStage (∅ : V) (a : V)) =
      relativeConstructibleStage (∅ : V) (value graph (a : V)) := by
  have all : ∀ a : Ordinal V, (a : V) ∈ hull →
      value graph (relativeConstructibleStage (∅ : V) (a : V)) =
        relativeConstructibleStage (∅ : V) (value graph (a : V)) := by
    apply transfinite_induction _ (stageImage_defined (hull := hull) (graph := graph))
    intro a previous inside
    by_cases zero : (a : V) = ∅
    · have initial : relativeConstructibleStage (∅ : V) (∅ : V) = ({∅} : V) := by
        rw [stage_zero_of_transitive (inferInstance : IsTransitive (∅ : V))]
        simp
      rw [zero, collapse.empty_value closed.empty, initial,
        collapse.singleton_value closed.empty (closed.singleton closed.empty),
        collapse.empty_value closed.empty]
    by_cases next : (a : V) = SetTheory.succ (⋃ˢ (a : V))
    · have before : (⋃ˢ (a : V)) ∈ (a : V) :=
        (congrArg (fun t : V => ⋃ˢ (a : V) ∈ t) next).mpr (mem_succ_self _)
      let b := (a.ordinal.of_mem before).toOrdinal
      have bIn : (b : V) ∈ hull := closed.union inside
      have sameStage : relativeConstructibleStage (∅ : V) (a : V) =
          definableSubsets (relativeConstructibleStage (∅ : V) (b : V)) :=
        (congrArg (relativeConstructibleStage (∅ : V)) next).trans (stage_successor (∅ : V) b)
      have imageIndex : value graph (a : V) = SetTheory.succ (value graph (b : V)) :=
        (congrArg (value graph) next).trans (collapse.successor_value bIn (next ▸ inside))
      have imageOrdinal := collapse.ordinal_value bIn b.ordinal
      calc
        value graph (relativeConstructibleStage (∅ : V) (a : V)) =
            value graph (definableSubsets (relativeConstructibleStage (∅ : V) (b : V))) :=
          congrArg (value graph) sameStage
        _ = definableSubsets (value graph (relativeConstructibleStage (∅ : V) (b : V))) :=
          closed.definableSubsets_image collapse (closed.stage bIn) (sameStage ▸ closed.stage inside)
        _ = definableSubsets (relativeConstructibleStage (∅ : V) (value graph (b : V))) :=
          congrArg definableSubsets (previous b before bIn)
        _ = relativeConstructibleStage (∅ : V) (SetTheory.succ (value graph (b : V))) :=
          (stage_successor (∅ : V) imageOrdinal.toOrdinal).symm
        _ = relativeConstructibleStage (∅ : V) (value graph (a : V)) :=
          congrArg (relativeConstructibleStage (∅ : V)) imageIndex.symm
    · obtain ⟨imageNonzero, imageLimit⟩ := closed.image_limit collapse inside a.ordinal zero next
      let imageOrdinal := (collapse.ordinal_value inside a.ordinal).toOrdinal
      apply mem_ext_iff.mpr
      intro z
      constructor
      · intro present
        obtain ⟨x, xIn, xStage, rfl⟩ := (collapse.value_members (closed.stage inside) z).mp present
        obtain ⟨b, bIn, before, xEarlier⟩ := closed.appearance_below xIn inside
          ((mem_stage_limit (∅ : V) a zero next x).mp xStage)
        let bOrdinal := (a.ordinal.of_mem before).toOrdinal
        have earlier := previous bOrdinal before bIn
        change value graph (relativeConstructibleStage (∅ : V) b) =
          relativeConstructibleStage (∅ : V) (value graph b) at earlier
        apply (mem_stage_limit (∅ : V) imageOrdinal imageNonzero imageLimit _).mpr
        refine ⟨value graph b, (collapse.value_mem_iff bIn inside).mpr before, ?_⟩
        rw [← earlier]
        exact (collapse.value_mem_iff xIn (closed.stage bIn)).mpr xEarlier
      · intro present
        obtain ⟨b, before, zEarlier⟩ :=
          (mem_stage_limit (∅ : V) imageOrdinal imageNonzero imageLimit z).mp present
        obtain ⟨original, originalIn, earlier, rfl⟩ := (collapse.value_members inside b).mp before
        let originalOrdinal := (a.ordinal.of_mem earlier).toOrdinal
        have maps := previous originalOrdinal earlier originalIn
        change value graph (relativeConstructibleStage (∅ : V) original) =
          relativeConstructibleStage (∅ : V) (value graph original) at maps
        rw [← maps] at zEarlier
        obtain ⟨x, xIn, xEarlier, rfl⟩ :=
          (collapse.value_members (closed.stage originalIn) z).mp zEarlier
        exact (collapse.value_mem_iff xIn (closed.stage inside)).mpr
          (stages_monotone (∅ : V) a original earlier x xEarlier)
  exact all a aIn

end OpenTuring.SetTheory.Classes.CondensationHull
