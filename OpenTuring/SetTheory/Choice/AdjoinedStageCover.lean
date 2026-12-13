module
public import OpenTuring.SetTheory.Classes.Coded.Extension
public import OpenTuring.SetTheory.Classes.Coded.TupleSemantics
public import OpenTuring.SetTheory.Choice.CodedOrdinalCover
public import OpenTuring.SetTheory.Classes.RelativeConstructibleModel

public section

open OpenTuring.SetTheory.Classes (RelativeConstructible base_in_class class_mem relativeConstructibleStage stage_in_class stage_zero_of_transitive stages_transitive)

open OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Classes (TransitiveClass)
open OpenTuring.SetTheory.Choice (OrdinalCover)
open OpenTuring.SetTheory.Graphs

open OpenTuring.SetTheory.Classes (ConstructiblePoint basePoint class_set_stage class_zf)

namespace OpenTuring.SetTheory.Graphs
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem _root_.OpenTuring.SetTheory.Choice.OrdinalCover.insert_one {C A : V} (populated : IsNonempty C) (cover : OrdinalCover C A) (b : V) :
    OrdinalCover C (insert b A) := by
  classical
  obtain ⟨α,f,fn,onto⟩ := cover
  let read (p : V) := if kpair.π₂ p = (α : V) then b else value f p
  have defined : ℒₛₑₜ-function₁[V] read := by
    let R (y p : V) := (kpair.π₂ p = (α : V) ∧ y = b) ∨ (kpair.π₂ p ≠ (α : V) ∧ y = value f p)
    have d : ℒₛₑₜ-relation[V] R := by unfold R; definability
    exact d.of_iff fun v => by by_cases h : kpair.π₂ (v 1) = (α : V) <;> simp [read,R,h]
  let inputs := C ×ˢ (α.succ : V)
  let g := functionGraphOver inputs read defined
  have valid : g ∈ (insert b A) ^ inputs := by
    apply functionGraphOver_function
    intro p hp
    obtain ⟨c,hc,i,hi,rfl⟩ := mem_prod_iff.mp hp
    rcases mem_succ_iff.mp hi with rfl | early
    · simp [read]
    · have old : (⟨c,i⟩ₖ : V) ∈ C ×ˢ (α : V) := mem_prod_iff.mpr ⟨c,hc,i,early,rfl⟩
      have ne : i ≠ (α : V) := fun e => mem_irrefl _ (e ▸ early)
      have h := onto ▸ value_mem_range fn old
      exact mem_insert.mpr (.inr (by simpa only [read,kpair.π₂_kpair,ite_eq_right ne] using h))
  refine ⟨α.succ,g,valid,mem_ext_iff.mpr fun y => ⟨fun h => range_subset_of_mem_function valid y h,fun h => ?_⟩⟩
  rcases mem_insert.mp h with rfl | old
  · obtain ⟨c,hc⟩ := populated.nonempty
    have p : (⟨c,(α : V)⟩ₖ : V) ∈ inputs := mem_prod_iff.mpr ⟨c,hc,_,mem_succ_self _,rfl⟩
    exact mem_range_of_kpair_mem ((functionGraphOver_apply _ _ _ _ _).mpr ⟨p,by simp [read]⟩)
  · obtain ⟨p,hit⟩ := mem_range_iff.mp (onto.symm ▸ old)
    obtain ⟨c,hc,i,hi,rfl⟩ := mem_prod_iff.mp (mem_of_mem_functions fn hit).1
    have ne : i ≠ (α : V) := fun e => mem_irrefl _ (e ▸ hi)
    letI := IsFunction.of_mem fn
    exact mem_range_of_kpair_mem ((functionGraphOver_apply _ _ _ _ _).mpr
      ⟨mem_prod_iff.mpr ⟨c,hc,i,mem_succ_iff.mpr (.inr hi),rfl⟩,by
        simp only [read,kpair.π₂_kpair,ite_eq_right ne,value_of_entry hit]⟩)

end OpenTuring.SetTheory.Graphs
namespace OpenTuring.SetTheory.RelativeHierarchy
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

open OpenTuring.SetTheory.Graphs

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private theorem extension_initial_bound {X h : V}
    (members : ∀ p ∈ h, RelativeConstructible X p) :
    ∃ β : Ordinal V, X ∈ relativeConstructibleStage X β.val ∧
      extensionBase X h ⊆ insert h (relativeConstructibleStage X β.val) := by
  obtain ⟨β, bound⟩ := class_set_stage (X := X) (A := insert X h) (fun p hp => by
    rcases mem_insert.mp hp with rfl | old
    · exact base_in_class _
    · exact members _ old)
  let S := relativeConstructibleStage X β.val
  have boundH : h ⊆ S := fun p hp => bound p (mem_insert.mpr (.inr hp))
  have boundX : X ∈ S := bound X (mem_insert.mpr (.inl rfl))
  have padded : IsTransitive (insert h S) := ⟨fun p hp q hq => mem_insert.mpr (.inr (by
    rcases mem_insert.mp hp with rfl | old
    · exact boundH _ hq
    · exact (stages_transitive X β).transitive _ old _ hq))⟩
  have roots : ({X,h} : V) ⊆ insert h S := by
    intro p hp
    rcases mem_insert.mp hp with rfl | single
    · exact mem_insert.mpr (.inr boundX)
    · exact mem_insert.mpr (.inl (mem_singleton_iff.mp single))
  have incl := TransitiveClosure.transClosure_monotonic roots
  rw [(TransitiveClosure.transClosure_eq_self_iff).mpr padded] at incl
  exact ⟨β,boundX,incl⟩

private theorem lift_ordinalCover {P Q : V → Prop}
    [TransitiveClass P] [TransitiveClass Q]
    [Nonempty (Subtype P)] [Nonempty (Subtype Q)]
    [(Subtype P)↓[ℒₛₑₜ] ⊧* 𝗭𝗙] [(Subtype Q)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    (includePoint : ∀ x, P x → Q x) (C S : Subtype P)
    (chart : OrdinalCover C S) :
    OrdinalCover (⟨C.val, includePoint _ C.property⟩ : Subtype Q)
      (⟨S.val, includePoint _ S.property⟩ : Subtype Q) := by
  let lift (t : Subtype P) : Subtype Q := ⟨t.val, includePoint _ t.property⟩
  obtain ⟨α, g, fn, onto⟩ := chart
  let δpoint : Subtype Q := lift α.val
  have ambientOrdinal : IsOrdinal (α.val.val : V) :=
    (TransitiveClass.ordinal_iff (P := P) α.val).mp α.ordinal
  have ordinalδ : IsOrdinal δpoint := (TransitiveClass.ordinal_iff (P := Q) δpoint).mpr ambientOrdinal
  let δ : Ordinal (Subtype Q) := ⟨δpoint, ordinalδ⟩
  have inOld : g.val ∈ S.val ^ (C.val ×ˢ (α.val.val : V)) := by
    have read := (class_function_iff (P := P) g (C ×ˢ α.val) S).mp fn
    rw [class_product_val] at read
    exact read
  have inNew : lift g ∈ (lift S) ^ (lift C ×ˢ δ.val) := by
    apply (class_function_iff (P := Q) (lift g) (lift C ×ˢ δ.val) (lift S)).mpr
    rw [class_product_val]
    exact inOld
  have ontoNew : range (lift g) = lift S := by
    apply Subtype.ext
    rw [class_range_val (P := Q)]
    exact (class_range_val (P := P) g).symm.trans (congrArg (fun y : Subtype P => y.val) onto)
  exact ⟨δ, lift g, inNew, ontoNew⟩

/-- If every member of the adjoined parameter was already constructible,
one old stage contains its transitive descendants. Only the parameter and
the transitive base itself need to be adjoined to cover the initial stage. -/
theorem extension_initial_cover {X h : V} (transitive : IsTransitive X)
    (members : ∀ p ∈ h, RelativeConstructible X p)
    (covers : letI := class_zf X; ∀ S : ConstructiblePoint X, IsNonempty S → OrdinalCover (basePoint X) S)
    (inhabited : IsNonempty X) :
    letI := class_zf (extensionBase X h)
    OrdinalCover (⟨X,extension_has_base X h⟩ : ExtendedPoint X h)
      (⟨relativeConstructibleStage (extensionBase X h) (∅ : V),stage_in_class _ ⊥⟩ : ExtendedPoint X h) := by
  let B := extensionBase X h
  letI : (ExtendedPoint X h)↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := class_zf (extensionBase X h)
  letI : (ConstructiblePoint X)↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := class_zf X
  let lift (t : ConstructiblePoint X) : ExtendedPoint X h := ⟨t.val,extension_contains_class transitive h t.property⟩
  let C : ExtendedPoint X h := ⟨X,extension_has_base X h⟩
  let H : ExtendedPoint X h := ⟨h,extension_has_parameter X h⟩
  let base := basePoint B
  obtain ⟨β,boundX,baseBound⟩ := extension_initial_bound members
  let S : ConstructiblePoint X := ⟨relativeConstructibleStage X β.val, stage_in_class X β⟩
  have initial : OrdinalCover (basePoint X) S := covers S ⟨basePoint X,boundX⟩
  have included (x : V) : RelativeConstructible X x → RelativeConstructible B x :=
    extension_contains_class transitive h
  have chart : OrdinalCover C (lift S) :=
    lift_ordinalCover included (basePoint X) S initial
  obtain ⟨a,ha⟩ := inhabited.nonempty
  have pop : IsNonempty C := ⟨⟨a,class_mem C.property ha⟩,ha⟩
  have full := (chart.insert_one pop H).insert_one pop base
  let Z : ExtendedPoint X h := ⟨relativeConstructibleStage B (∅ : V),stage_in_class B ⊥⟩
  have zero : Z.val = insert B B := stage_zero_of_transitive (TransitiveClosure.isTransitive_transClosure (x := ({X,h} : V)))
  change OrdinalCover C Z
  apply full.subset
  · intro y hy
    rcases mem_insert.mp (zero ▸ (show y.val ∈ Z.val from hy)) with eq | contained
    · exact mem_insert.mpr (.inl (Subtype.ext eq))
    · rcases mem_insert.mp (baseBound y.val contained) with eq | old
      · exact mem_insert.mpr (.inr (mem_insert.mpr (.inl (Subtype.ext eq))))
      · exact mem_insert.mpr (.inr (mem_insert.mpr (.inr old)))
  · refine ⟨base,?_⟩
    change B ∈ Z.val
    rw [zero]
    exact mem_insert.mpr (.inl rfl)

end OpenTuring.SetTheory.RelativeHierarchy
