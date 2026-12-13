module
public import OpenTuring.Theory.I0.Iteration.Hulls.TailRuns

public section

open OpenTuring.SetTheory.Classes (relativeConstructibleStage relativeConstructibleStage_defines)

open OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory
namespace OpenTuring.Theory.I0.Iteration

open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory

open OpenTuring.SetTheory.Classes (relativeConstructibleStageDef)
open OpenTuring.SetTheory.RelativeHierarchy

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

@[expose] def OrdinalSupport (p : V) : Prop :=
  Seq p ∧ lh p ∈ (ω : V) ∧ ∀ i ∈ lh p, IsOrdinal (znth p i)

def ordinalSupportDef : SetTheorySemisentence 1 :=
  “p. :Seq p ∧ ∃ len N, !lh.dfn len p ∧ !isω N ∧ len ∈ N ∧ ∀ i ∈ len, ∃ a, !znth.dfn a p i ∧ !IsOrdinal.dfn a”

theorem ordinalSupport_defines : ℒₛₑₜ-predicate[V] OrdinalSupport via ordinalSupportDef :=
  .mk fun v => by simp [ordinalSupportDef, OrdinalSupport, seq.defined.iff, lh.defined.iff, ω.defined.iff,
    znth.defined.iff, IsOrdinal.defined.iff, Matrix.comp_vecCons', Function.comp_def, Matrix.vec_single_eq_const]

/-- A representative of the internal limit stores an ordinal-indexed
hull, its finite ordinal support, a starting time and a point of the hull. -/
@[expose] def InnerHullTrace (C seed code trace : V) : Prop :=
  ∃ a p n x maps : V, code = (⟨⟨a,p⟩ₖ,⟨n,x⟩ₖ⟩ₖ : V) ∧ IsOrdinal a ∧ OrdinalSupport p ∧ n ∈ (ω : V) ∧
    let S := relativeConstructibleStage C a
    let H := definableHull (insert p (insert C C)) S
    x ∈ H ∧ CanonicalHullDiagram (⋃ˢ C) C S p seed maps ∧
      (∀ i ∈ (ω : V), n ⊆ i → znth maps i ∈ H ^ H) ∧ CarrierRun H maps n x trace

def innerHullTraceDef : SetTheorySemisentence 4 :=
  “C seed code trace. ∃ a p n x maps left right N low S HH B D,
    !kpair.dfn left a p ∧ !kpair.dfn right n x ∧ !kpair.dfn code left right ∧ !IsOrdinal.dfn a ∧
    !ordinalSupportDef p ∧ !isω N ∧ n ∈ N ∧ !sUnion.dfn low C ∧ !relativeConstructibleStageDef S C a ∧
    !insert.dfn B C C ∧ !insert.dfn D p B ∧ !definableHullDef HH D S ∧ x ∈ HH ∧
    !canonicalHullDiagramDef low C S p seed maps ∧ (∀ i ∈ N, !isSubsetOf n i → ∃ g, !znth.dfn g maps i ∧
      !OpenTuring.SetTheory.Graphs.functionGraph g HH HH) ∧ !carrierRunDef HH maps n x trace”

theorem innerHullTrace_defines : ℒₛₑₜ-relation₄[V] InnerHullTrace via innerHullTraceDef :=
  .mk fun v => by simp [innerHullTraceDef, InnerHullTrace, kpair.defined.iff, IsOrdinal.defined.iff,
    ordinalSupport_defines.iff, ω.defined.iff, sUnion.defined.iff, relativeConstructibleStage_defines.iff,
    insert.defined.iff, definableHull_defines.iff, canonicalHullDiagram_defines.iff, Subset.defined_isSubsetOf.iff,
    znth.defined.iff, OpenTuring.SetTheory.Graphs.functionGraph_defines.iff, carrierRun_defines.iff, Matrix.comp_vecCons',
    Function.comp_def, Matrix.vec_single_eq_const]

theorem inner_hull_trace_unique {C seed code f g : V} (first : InnerHullTrace C seed code f)
    (second : InnerHullTrace C seed code g) : f = g := by
  obtain ⟨a,p,n,x,maps,rfl,_,_,_,_,diagram,_,run⟩ := first
  obtain ⟨b,q,m,y,other,tag,_,_,_,_,otherDiagram,_,otherRun⟩ := second
  obtain ⟨left,right⟩ := kpair_inj tag
  obtain ⟨rfl,rfl⟩ := kpair_inj left
  obtain ⟨rfl,rfl⟩ := kpair_inj right
  have same := canonical_hull_diagram_unique diagram otherDiagram
  exact run.unique (same.symm ▸ otherRun)

@[expose] def InnerHullCompare (R : V → V → Prop) (C seed p q : V) : Prop :=
  ∃ f g, InnerHullTrace C seed p f ∧ InnerHullTrace C seed q g ∧ TailValueCompare R f g

def innerHullCompareDef (relation : SetTheorySemisentence 2) : SetTheorySemisentence 4 :=
  let compares := tailValueCompareDef relation
  “C seed p q. ∃ f g, !innerHullTraceDef C seed p f ∧ !innerHullTraceDef C seed q g ∧ !compares f g”

theorem innerHullCompare_defines {R : V → V → Prop} {relation : SetTheorySemisentence 2}
    (defined : ℒₛₑₜ-relation[V] R via relation) :
    ℒₛₑₜ-relation₄[V] (InnerHullCompare R) via innerHullCompareDef relation :=
  .mk fun v => by simp [innerHullCompareDef, InnerHullCompare, innerHullTrace_defines.iff,
    (tailValueCompare_defines defined).iff, Matrix.comp_vecCons', Function.comp_def, Matrix.vec_single_eq_const]

theorem inner_hull_compare_iff {R : V → V → Prop} {C seed p q f g : V}
    (first : InnerHullTrace C seed p f) (second : InnerHullTrace C seed q g) :
    InnerHullCompare R C seed p q ↔ TailValueCompare R f g := by
  constructor
  · rintro ⟨f',g',atF,atG,compares⟩
    rwa [inner_hull_trace_unique atF first, inner_hull_trace_unique atG second] at compares
  · exact fun compares => ⟨f,g,first,second,compares⟩

end OpenTuring.Theory.I0.Iteration
