module
public import OpenTuring.SetTheory.Classes.RelativeConstructibleStages
public import OpenTuring.SetTheory.Rank.FoundationCollection

/-! Set bounds and elementary closure operations for the relative constructible class. -/
@[expose] public section

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation

namespace OpenTuring.SetTheory.Classes

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Rank

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Any set of constructible points is covered by one constructible stage. -/
theorem class_set_stage {X A : V} (present : ∀ x ∈ A, RelativeConstructible X x) :
    ∃ α : Ordinal V, A ⊆ relativeConstructibleStage X (α : V) := by
  let appears (x a : V) := IsOrdinal a ∧ x ∈ relativeConstructibleStage X a
  have appearsDef : ℒₛₑₜ-relation[V] appears := by
    have := (relativeConstructibleStage_defines (V := V)).to_definable
    unfold appears
    definability
  obtain ⟨C, covers⟩ := boundedCollection_of_zf appears appearsDef A
  let ords := sep C IsOrdinal (by definability)
  have ord (a : V) (ha : a ∈ ords) : IsOrdinal a := (mem_sep_iff.mp ha).2
  let sup := (IsOrdinal.sUnion ord).toOrdinal
  refine ⟨sup, fun x hx => ?_⟩
  obtain ⟨a, ha, hOrd, entry⟩ := covers x hx (present x hx)
  have aOrd : a ∈ ords := mem_sep_iff.mpr ⟨ha, hOrd⟩
  have le : hOrd.toOrdinal ≤ sup := fun y hy => mem_sUnion_iff.mpr ⟨a, aOrd, hy⟩
  exact stages_subset X le x entry

theorem class_pair {X x y : V} (left : RelativeConstructible X x) (right : RelativeConstructible X y) :
    RelativeConstructible X ({x, y} : V) := by
  obtain ⟨a, cover⟩ := class_set_stage (A := ({x, y} : V)) (by
    intro z hz
    rcases mem_insert.mp hz with rfl | hy
    · exact left
    · exact (mem_singleton_iff.mp hy).symm ▸ right)
  let S := relativeConstructibleStage X (a : V)
  let args : Fin 2 → StagePoint S := ![⟨x, cover _ (by simp)⟩, ⟨y, cover _ (by simp)⟩]
  have reads (z : StagePoint S) : z.val ∈ ({x,y} : V) ↔
      (“z x y. z = x ∨ z = y” : SetTheorySemisentence 3).Evalb (Fin.cases z args) := by
    change z.val ∈ ({x,y} : V) ↔ z = args 0 ∨ z = args 1
    simp [args, Subtype.ext_iff]
  exact ⟨a.succ, a.succ.ordinal, (stage_successor X a).symm ▸
    subset_defined_in_stage _ args cover reads⟩

theorem class_union {X u : V} (present : RelativeConstructible X u) :
    RelativeConstructible X (⋃ˢ u) := by
  obtain ⟨a, ordinal, inStage⟩ := present
  let α := ordinal.toOrdinal
  let S := relativeConstructibleStage X a
  let args : Fin 1 → StagePoint S := ![⟨u, inStage⟩]
  have transitive := stages_transitive X α
  have cover : (⋃ˢ u) ⊆ S := by
    intro z hz
    obtain ⟨y, hu, hz⟩ := mem_sUnion_iff.mp hz
    exact transitive.transitive y (transitive.transitive u inStage y hu) z hz
  have reads (z : StagePoint S) : z.val ∈ ⋃ˢ u ↔
      (“z u. ∃ y ∈ u, z ∈ y” : SetTheorySemisentence 2).Evalb (Fin.cases z args) := by
    change z.val ∈ ⋃ˢ u ↔ ∃ y : StagePoint S, y.val ∈ u ∧ z.val ∈ y.val
    constructor
    · intro hz
      obtain ⟨y, hu, hz⟩ := mem_sUnion_iff.mp hz
      exact ⟨⟨y, transitive.transitive u inStage y hu⟩, hu, hz⟩
    · rintro ⟨y, hu, hz⟩
      exact mem_sUnion_iff.mpr ⟨y.val, hu, hz⟩
  exact ⟨α.succ, α.succ.ordinal, (stage_successor X α).symm ▸
    subset_defined_in_stage _ args cover reads⟩

/-- The powerset relative to the class contains precisely the constructible
subsets of its argument and is itself constructible. -/
theorem class_powerset {X x : V} (present : RelativeConstructible X x) :
    ∃ p, RelativeConstructible X p ∧ ∀ y, y ∈ p ↔ y ⊆ x ∧ RelativeConstructible X y := by
  have pred : ℒₛₑₜ-predicate[V] (RelativeConstructible X) := by
    let : ℒₛₑₜ-relation[V] RelativeConstructible := (relativeConstructible_defines (V := V)).to_definable
    exact Language.DefinableRel.comp (P := RelativeConstructible) (Language.DefinableFunction.const X)
      (Language.DefinableFunction.projection 0)
  let p := sep (℘ x) (RelativeConstructible X) pred
  have members (y : V) : y ∈ p ↔ y ⊆ x ∧ RelativeConstructible X y := by
    simp only [p, mem_sep_iff, mem_power_iff]
  obtain ⟨a, pBound⟩ := class_set_stage (fun y hy => ((members y).mp hy).2)
  obtain ⟨b, ordinal, xBound⟩ := present
  let α := max a ordinal.toOrdinal
  let S := relativeConstructibleStage X (α : V)
  have xIn : x ∈ S := stages_subset X (le_max_right a ordinal.toOrdinal) x xBound
  have cover : p ⊆ S := subset_trans pBound (stages_subset X (le_max_left a ordinal.toOrdinal))
  let args : Fin 1 → StagePoint S := ![⟨x, xIn⟩]
  have transitive := stages_transitive X α
  have reads (y : StagePoint S) : y.val ∈ p ↔
      (“y x. ∀ z ∈ y, z ∈ x” : SetTheorySemisentence 2).Evalb (Fin.cases y args) := by
    have tuple : (Fin.cases y args : Fin 2 → StagePoint S) = ![y, args 0] :=
      funext fun i => Fin.cases rfl (fun j => Fin.cases rfl (fun k => k.elim0) j) i
    simp [tuple, args, members, subset_def]
    exact ⟨fun h z _ hz => h.1 z hz,
      fun h => ⟨fun z hz => h z (transitive.transitive _ y.property z hz) hz, ⟨α, α.ordinal, y.property⟩⟩⟩
  refine ⟨p, ⟨α.succ, α.succ.ordinal, ?_⟩, members⟩
  exact (stage_successor X α).symm ▸ subset_defined_in_stage _ args cover reads


theorem class_inter {X A B : V} (hasA : RelativeConstructible X A) (hasB : RelativeConstructible X B) :
    RelativeConstructible X (A ∩ B) := by
  obtain ⟨α, inA, inB⟩ := same_stage hasA hasB
  let S := relativeConstructibleStage X (α : V)
  let parameters : Fin 2 → StagePoint S := ![⟨A, inA⟩, ⟨B, inB⟩]
  have included : A ∩ B ⊆ S := fun x hx =>
    (stages_transitive X α).transitive A inA x (mem_inter_iff.mp hx).1
  have defined := subset_defined_in_stage “x a b. x ∈ a ∧ x ∈ b” parameters included
    (fun x => (show x.val ∈ A ∩ B ↔ x.val ∈ A ∧ x.val ∈ B from mem_inter_iff))
  exact ⟨α.succ, α.succ.ordinal, (stage_successor X α).symm ▸ defined⟩

theorem class_sdiff {X A B : V} (hasA : RelativeConstructible X A) (hasB : RelativeConstructible X B) :
    RelativeConstructible X (A \ B) := by
  obtain ⟨α, inA, inB⟩ := same_stage hasA hasB
  let S := relativeConstructibleStage X (α : V)
  let parameters : Fin 2 → StagePoint S := ![⟨A, inA⟩, ⟨B, inB⟩]
  have included : A \ B ⊆ S := fun x hx =>
    (stages_transitive X α).transitive A inA x (mem_sdiff_iff.mp hx).1
  have defined := subset_defined_in_stage “x a b. x ∈ a ∧ x ∉ b” parameters included
    (fun x => (show x.val ∈ A \ B ↔ x.val ∈ A ∧ x.val ∉ B from mem_sdiff_iff))
  exact ⟨α.succ, α.succ.ordinal, (stage_successor X α).symm ▸ defined⟩

end OpenTuring.SetTheory.Classes
