module
public import OpenTuring.Theory.I0.Iteration.Choice.ChoiceForcingHistory
public import OpenTuring.SetTheory.Forcing.Rank.LevyConditions
public import OpenTuring.SetTheory.Forcing.Choice

public section

open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory.Choice (OrdinalCover)

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.SetTheory.Forcing
open OpenTuring.SetTheory (MembershipEndEmbedding)
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.OrdinalChoice

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {Q order one : V}
variable (trans : ∀ a ∈ Q, ∀ b ∈ Q, ∀ c ∈ Q, Refines order a b → Refines order b c → Refines order a c)
variable (G : GroundGeneric Q (Refines order)) (refl : ∀ p ∈ Q, Refines order p p)
variable (topIn : one ∈ Q) (top : ∀ p ∈ Q, Refines order p one)

private theorem column_dense_generic {γ : Ordinal V} {X x : V} (poset : Q = levy (γ : V) X)
    (reads : ∀ p ∈ Q, ∀ q ∈ Q, Refines order p q ↔ q ⊆ p)
    (closed : OpenTuring.SetTheory.Rank.SuccClosed γ) (cardinal : ∀ α ∈ (γ : V), ¬∃ f ∈ (γ : V) ^ α, range f = (γ : V))
    (hx : x ∈ X) {i y : V} (hi : i ∈ (γ : V)) (hy : y ∈ x) :
    ∃ p, G.holds p ∧ (⟨i,x⟩ₖ : V) ∈ domain p ∧ ∃ j ∈ (γ : V), (⟨(⟨j,x⟩ₖ : V),y⟩ₖ : V) ∈ p := by
  let good (p : V) := (⟨i,x⟩ₖ : V) ∈ domain p ∧ ∃ j ∈ (γ : V), (⟨(⟨j,x⟩ₖ : V),y⟩ₖ : V) ∈ p
  apply G.meets_predicate good (by unfold good; definability)
  intro p hp
  obtain ⟨q,hq,pq,atI,atY⟩ := levy_column_dense closed cardinal (poset ▸ hp) hi hx hy
  have hq' : q ∈ Q := poset.symm ▸ hq
  exact ⟨q,hq',(reads q hq' p hp).mpr pq,atI,atY⟩

include topIn top in
/-- The union of the actual generic filter for Col(γ,<X) gives a
surjection from check γ onto each nonempty checked member of X. -/
theorem generic_levy_column {γ : Ordinal V} {X x : V} (poset : Q = levy (γ : V) X)
    (reads : ∀ p ∈ Q, ∀ q ∈ Q, Refines order p q ↔ q ⊆ p)
    (closed : OpenTuring.SetTheory.Rank.SuccClosed γ) (positive : (0 : V) ∈ (γ : V))
    (cardinal : ∀ α ∈ (γ : V), ¬∃ f ∈ (γ : V) ^ α, range f = (γ : V))
    (hx : x ∈ X) (pop : IsNonempty x) :
    letI := generic_extension_zf trans G refl topIn top
    ∃ g ∈ (check trans G refl one x) ^ (check trans G refl one (γ : V)), range g = check trans G refl one x := by
  let M := GenericExtension trans G refl
  letI := generic_extension_zf trans G refl topIn top
  let j := checkEmbedding trans G refl topIn top
  let f := j.toEmbedding
  obtain ⟨F,raw⟩ := generic_filter_set trans G refl one
  let U := ⋃ˢ F
  have hit (i y : V) : (⟨(⟨f i,f x⟩ₖ : M),f y⟩ₖ : M) ∈ U ↔ ∃ p, G.holds p ∧ (⟨(⟨i,x⟩ₖ : V),y⟩ₖ : V) ∈ p := by
    rw [← j.map_kpair i x,← j.map_kpair (⟨i,x⟩ₖ : V) y]
    constructor
    · intro h
      obtain ⟨t,ht,inside⟩ := mem_sUnion_iff.mp h
      obtain ⟨p,hp,rfl⟩ := (raw t).mp ht
      exact ⟨p,hp,(j.mem_iff _ p).mp inside⟩
    · rintro ⟨p,hp,inside⟩
      exact mem_sUnion_iff.mpr ⟨f p,(raw _).mpr ⟨p,hp,rfl⟩,(j.mem_iff _ p).mpr inside⟩
  let rule (u v : M) := (⟨(⟨u,f x⟩ₖ : M),v⟩ₖ : M) ∈ U
  let g := boundedRelationGraph (f (γ : V)) (f x) rule (by unfold rule; definability)
  have atG {i y : V} (hi : i ∈ (γ : V)) (hy : y ∈ x) :
      (⟨f i,f y⟩ₖ : M) ∈ g ↔ ∃ p, G.holds p ∧ (⟨(⟨i,x⟩ₖ : V),y⟩ₖ : V) ∈ p :=
    ⟨fun h => (hit i y).mp (boundedRelationGraph_reads.mp h).2.2,fun h => boundedRelationGraph_reads.mpr
      ⟨(j.mem_iff i (γ : V)).mpr hi,(j.mem_iff y x).mpr hy,(hit i y).mpr h⟩⟩
  have typed {p : V} (hp : G.holds p) := mem_levy.mp (poset ▸ G.condition p hp)
  obtain ⟨seed,first⟩ := pop.nonempty
  have fn : g ∈ (f x) ^ (f (γ : V)) := by
    apply mem_function.intro fun _ h => (mem_boundedRelationGraph.mp h).1
    intro u hu
    obtain ⟨i,hi,rfl⟩ := (j.mem_image_iff u (γ : V)).mp hu
    obtain ⟨p,hp,present,_⟩ := column_dense_generic G poset reads closed cardinal hx hi first
    obtain ⟨y,entry⟩ := mem_domain_iff.mp present
    have hy := (typed hp).2.2.2 i x y entry
    refine ⟨f y,(atG hi hy).mpr ⟨p,hp,entry⟩,fun v hv => ?_⟩
    have inX := (boundedRelationGraph_reads.mp hv).2.1
    obtain ⟨z,hz,rfl⟩ := (j.mem_image_iff v x).mp inX
    obtain ⟨q,hq,also⟩ := (atG hi hz).mp hv
    obtain ⟨t,ht,tp,tq⟩ := G.directed hp hq
    letI := (typed ht).2.1
    have psub := (reads t (G.condition t ht) p (G.condition p hp)).mp tp
    have qsub := (reads t (G.condition t ht) q (G.condition q hq)).mp tq
    exact congrArg f (IsFunction.unique (qsub _ also) (psub _ entry))
  refine ⟨g,fn,subset_antisymm (range_subset_of_mem_function fn) (fun z hz => ?_)⟩
  obtain ⟨y,hy,rfl⟩ := (j.mem_image_iff z x).mp hz
  obtain ⟨p,hp,_,i,hi,entry⟩ := column_dense_generic G poset reads closed cardinal hx positive hy
  exact mem_range_of_kpair_mem ((atG hi hy).mpr ⟨p,hp,entry⟩)

private theorem singleton_history_choice (γ : Ordinal V) (a : V) : HistoryChoiceOn (γ : V) ({a} : V) := by
  let C := ({a} : V)
  have only (i : V) (hi : i ∈ C) : i = a := mem_singleton_iff.mp hi
  have inC : a ∈ C := mem_singleton_iff.mpr rfl
  intro r _ available
  let g := functionGraphOver (γ : V) (fun _ => a) (by definability)
  have gf : g ∈ C ^ (γ : V) := functionGraphOver_function (γ : V) C (fun _ => a) _ (fun _ _ => inC)
  letI := IsFunction.of_mem gf
  refine ⟨g,gf,fun i hi y entry => ?_⟩
  let prior := g ↾ i
  have rangeIn : range prior ⊆ C := by
    intro z hz
    obtain ⟨t,hit⟩ := mem_range_iff.mp hz
    exact (mem_of_mem_functions gf (kpair_mem_restrict_iff.mp hit).1).2
  have pf : prior ∈ C ^ i := by
    have start := mem_function_of_mem_function_of_subset (IsFunction.mem_function (g ↾ i)) rangeIn
    simpa only [domain_restrict_eq,domain_eq_of_mem_function gf,inter_eq_right_of_subset (γ.ordinal.toIsTransitive.transitive _ hi)] using start
  obtain ⟨z,hz,yes⟩ := available i hi prior pf
  have hy := (mem_of_mem_functions gf ((OpenTuring.SetTheory.Coding.SetAssignments.at_iff_mem_kpair g i y).mp entry)).2
  exact ((only z hz).trans (only y hy).symm) ▸ yes

/-- An ordinal enumeration makes choice on this state space possible at
any ordinal length, even for relations first appearing in the extension. -/
theorem history_choice_on_of_enumeration (γ β : Ordinal V) {Y f : V} (fn : f ∈ Y ^ (β : V))
    (onto : range f = Y) : HistoryChoiceOn (γ : V) Y := by
  let C := ({(∅ : V)} : V)
  have pop : IsNonempty C := ⟨∅,mem_singleton_iff.mpr rfl⟩
  have cover : OrdinalCover C Y := (OrdinalCover.ordinal C pop β).comp fn onto
  exact history_choice_on_of_ordinal_cover γ pop (singleton_history_choice γ ∅) cover

end OpenTuring.SetTheory.Forcing
