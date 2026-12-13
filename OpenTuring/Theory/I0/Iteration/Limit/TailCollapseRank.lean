module
public import OpenTuring.SetTheory.Rank.CodedEmbedding
public import OpenTuring.SetTheory.Classes.Coded.Extension
public import OpenTuring.SetTheory.Graphs.DefinableGraphs

public section

open OpenTuring.SetTheory.Classes (RelativeConstructible class_mem)

open OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Classes (TransitiveClass)
open OpenTuring.SetTheory.Graphs

open OpenTuring.SetTheory.Classes (ConstructiblePoint basePoint class_zf)

namespace OpenTuring.SetTheory.RelativeHierarchy
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory

open OpenTuring.SetTheory.Rank (cumulativeLevel cumulativeLevel_defined cumulativeLevel_mono mem_cumulativeLevel)
open OpenTuring.SetTheory.Coding.SetAssignments (CodedElementary)
open OpenTuring.SetTheory.Coding.AssignmentCode (At)
open OpenTuring.SetTheory.Graphs
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private theorem rank_table (α : Ordinal V) :
    ∃ table : V, ∀ b ∈ α.val, znth table b = cumulativeLevel b := by
  let g := functionGraphOver α.val cumulativeLevel cumulativeLevel_defined
  have entry (b : V) (hb : b ∈ α.val) : (⟨b,cumulativeLevel b⟩ₖ : V) ∈ g :=
    (functionGraphOver_apply _ _ _ _ _).mpr ⟨hb,rfl⟩
  have fn : g ∈ range g ^ α.val := functionGraphOver_function _ _ _ _ fun b hb => mem_range_of_kpair_mem (entry b hb)
  have seq : Seq g := ⟨IsFunction.of_mem fn,α.val,domain_eq_of_mem_function fn,α.ordinal⟩
  exact ⟨g,fun b hb => seq.znth_eq_of_mem (entry b hb)⟩

/-- Relative ranks through the old carrier agree as soon as the two
classes agree on its subsets. The ordinal induction uses set-sized
tables of levels from the two models. -/
theorem relative_rank_agreement {P Q : V → Prop} [TransitiveClass P] [TransitiveClass Q]
    [Nonempty (Subtype P)] [Nonempty (Subtype Q)] [(Subtype P)↓[ℒₛₑₜ] ⊧* 𝗭𝗙] [(Subtype Q)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    (oldOrd : ∀ a : Ordinal V, P a.val) (newOrd : ∀ a : Ordinal V, Q a.val)
    (γ : Ordinal V) (Y : V) (carrier : (cumulativeLevel (⟨γ,oldOrd γ⟩ : Subtype P)).val = Y)
    (agreement : ∀ z ⊆ Y, P z ↔ Q z) :
    (cumulativeLevel (⟨γ,newOrd γ⟩ : Subtype Q)).val = Y := by
  let a (i : Ordinal V) : Subtype P := ⟨i,oldOrd i⟩
  let b (i : Ordinal V) : Subtype Q := ⟨i,newOrd i⟩
  let ao (i : Ordinal V) := ((TransitiveClass.ordinal_iff (a i)).mpr i.ordinal).toOrdinal
  let bo (i : Ordinal V) := ((TransitiveClass.ordinal_iff (b i)).mpr i.ordinal).toOrdinal
  obtain ⟨f,hf⟩ := rank_table (ao γ.succ)
  obtain ⟨g,hg⟩ := rank_table (bo γ.succ)
  have readF (i : Ordinal V) (hi : i ≤ γ) : znth f.val i.val = (cumulativeLevel (a i)).val := by
    rw [← class_znth_val f (a i),hf (a i) (show i < γ.succ from lt_of_le_of_lt hi γ.lt_succ)]
  have readG (i : Ordinal V) (hi : i ≤ γ) : znth g.val i.val = (cumulativeLevel (b i)).val := by
    rw [← class_znth_val g (b i),hg (b i) (show i < γ.succ from lt_of_le_of_lt hi γ.lt_succ)]
  let R (i : V) := i ⊆ γ.val → znth f.val i = znth g.val i
  have induct : ∀ i : Ordinal V, R i.val := by
    apply transfinite_induction R (by unfold R; definability)
    intro i ih hi
    rw [readF i hi,readG i hi]
    apply mem_ext_iff.mpr
    intro x
    have previous (j : Ordinal V) (ji : j < i) :
        (cumulativeLevel (a j)).val = (cumulativeLevel (b j)).val := by
      have bound := (le_of_lt ji).trans (show i ≤ γ from hi)
      rw [← readF j bound,← readG j bound]
      exact ih j ji bound
    have fits (j : Ordinal V) (ji : j < i) : (cumulativeLevel (a j)).val ⊆ Y := by
      rw [← carrier]
      exact (TransitiveClass.subset_iff _ _).mp (cumulativeLevel_mono (a := ao j) (b := ao γ)
        ((TransitiveClass.subset_iff _ _).mpr ((le_of_lt ji).trans (show i ≤ γ from hi))))
    constructor
    · intro hx
      let pt : Subtype P := ⟨x,TransitiveClass.mem (cumulativeLevel (a i)).property hx⟩
      obtain ⟨j,ji,sub⟩ := (mem_cumulativeLevel (z := pt) (ao i)).mp hx
      let k := (IsOrdinal.of_mem (show j.val ∈ i.val from ji)).toOrdinal
      have low := (TransitiveClass.subset_iff pt (cumulativeLevel j)).mp sub
      have bounded := subset_trans low (fits k ji)
      let qt : Subtype Q := ⟨x,(agreement x bounded).mp pt.property⟩
      exact (mem_cumulativeLevel (z := qt) (bo i)).mpr ⟨b k,ji,(TransitiveClass.subset_iff _ _).mpr (previous k ji ▸ low)⟩
    · intro hx
      let qt : Subtype Q := ⟨x,TransitiveClass.mem (cumulativeLevel (b i)).property hx⟩
      obtain ⟨j,ji,sub⟩ := (mem_cumulativeLevel (z := qt) (bo i)).mp hx
      let k := (IsOrdinal.of_mem (show j.val ∈ i.val from ji)).toOrdinal
      have low : x ⊆ (cumulativeLevel (a k)).val := (previous k ji).symm ▸ (TransitiveClass.subset_iff qt (cumulativeLevel j)).mp sub
      let pt : Subtype P := ⟨x,(agreement x (subset_trans low (fits k ji))).mpr qt.property⟩
      exact (mem_cumulativeLevel (z := pt) (ao i)).mpr ⟨a k,ji,(TransitiveClass.subset_iff _ _).mpr low⟩
  exact (readG γ le_rfl).symm.trans ((induct γ (subset_refl _)).symm.trans ((readF γ le_rfl).trans carrier))

/-- The rank used here is computed in L(Y). In particular the conclusion
applies when Y is the image carrier in the transitive first limit. -/
theorem extension_models_relative_rank {Y k : V} (γ : Ordinal V)
    (rank : letI := class_zf Y
            (cumulativeLevel (⟨γ.succ,OpenTuring.SetTheory.Classes.ordinal_in_class Y γ.succ⟩ : ConstructiblePoint Y)).val = Y)
    (noNew : ∀ x ⊆ Y, RelativeConstructible (extensionBase Y k) x → RelativeConstructible Y x)
    (coded : letI := class_zf Y; CodedElementary (℘ (basePoint Y)).val k)
    (moves : ∃ x ∈ Y, ¬At (fun a b : V => a ∈ b) k x x) :
    letI := class_zf (extensionBase Y k)
    (ExtendedPoint Y k)↓[ℒₛₑₜ] ⊧ RankStatement.rankEmbeddingSentence := by
  letI := class_zf Y
  letI := class_zf (extensionBase Y k)
  let a : ConstructiblePoint Y := ⟨γ.succ,OpenTuring.SetTheory.Classes.ordinal_in_class Y γ.succ⟩
  have trans : IsTransitive Y := rank ▸ (TransitiveClass.transitive_iff (cumulativeLevel a)).mp
    (OpenTuring.SetTheory.Rank.level_transitive ((TransitiveClass.ordinal_iff a).mpr γ.succ.ordinal).toOrdinal)
  have agree (x : V) (sub : x ⊆ Y) := Iff.intro (extension_contains_class trans k) (noNew x sub)
  let C : ExtendedPoint Y k := ⟨Y,extension_has_base Y k⟩
  let index : ExtendedPoint Y k := ⟨γ,OpenTuring.SetTheory.Classes.ordinal_in_class (extensionBase Y k) γ⟩
  let δ := ((TransitiveClass.ordinal_iff index).mpr γ.ordinal).toOrdinal
  let graph : ExtendedPoint Y k := ⟨k,extension_has_parameter Y k⟩
  have idx : δ.succ.val = (⟨γ.succ,OpenTuring.SetTheory.Classes.ordinal_in_class (extensionBase Y k) γ.succ⟩ : ExtendedPoint Y k) :=
    Subtype.ext (TransitiveClass.succ_val index)
  have level : cumulativeLevel δ.succ.val = C := by
    rw [idx]
    exact Subtype.ext (relative_rank_agreement (OpenTuring.SetTheory.Classes.ordinal_in_class Y) (OpenTuring.SetTheory.Classes.ordinal_in_class (extensionBase Y k)) γ.succ Y rank agree)
  have power := (extension_power_agreement Y k).mpr agree
  have inner : CodedElementary (℘ C) graph := class_codedElementary_of_ambient (power ▸ coded)
  obtain ⟨x,hx,neq⟩ := moves
  let pt : ExtendedPoint Y k := ⟨x,class_mem C.property hx⟩
  refine RankStatement.models_iff_embedding.mpr ⟨δ,graph,?_⟩
  rw [OpenTuring.SetTheory.Rank.level_succ δ.succ,level]
  exact ⟨inner,pt,mem_power_iff.mpr (((TransitiveClass.transitive_iff C).mpr trans).transitive pt hx),
    fun h => neq ((class_at_iff graph pt pt).mp h)⟩

end OpenTuring.SetTheory.RelativeHierarchy
