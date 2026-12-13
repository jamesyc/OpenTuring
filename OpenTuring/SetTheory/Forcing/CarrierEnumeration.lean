module
public import OpenTuring.SetTheory.Forcing.Extension
public import OpenTuring.SetTheory.Choice.HistorySurjection

@[expose] public section
namespace OpenTuring.SetTheory.Forcing
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Graphs
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Conditions ordered by end extension of their function graphs. -/
noncomputable def extensionOrder (Q : V) : V :=
  boundedRelationGraph Q Q (fun p q : V => q ⊆ p) ((Subset.defined_isSubsetOf (V := V)).to_definable.retraction ![1,0])

theorem extensionOrder_subset (Q : V) : extensionOrder Q ⊆ Q ×ˢ Q :=
  fun _ hp => (mem_boundedRelationGraph.mp hp).1

theorem extensionOrder_iff {Q p q : V} : Refines (extensionOrder Q) p q ↔ p ∈ Q ∧ q ∈ Q ∧ q ⊆ p :=
  boundedRelationGraph_reads

theorem extensionOrder_trans (Q : V) :
    ∀ a ∈ Q, ∀ b ∈ Q, ∀ c ∈ Q, Refines (extensionOrder Q) a b → Refines (extensionOrder Q) b c → Refines (extensionOrder Q) a c :=
  fun a ha _ _ c hc ab bc => extensionOrder_iff.mpr ⟨ha,hc,subset_trans (extensionOrder_iff.mp bc).2.2 (extensionOrder_iff.mp ab).2.2⟩

theorem extensionOrder_refl (Q : V) : ∀ p ∈ Q, Refines (extensionOrder Q) p p :=
  fun p hp => extensionOrder_iff.mpr ⟨hp,hp,subset_refl p⟩

open OpenTuring.SetTheory.Choice

variable {Q order one : V}
variable (trans : ∀ a ∈ Q, ∀ b ∈ Q, ∀ c ∈ Q, Refines order a b → Refines order b c → Refines order a c)
variable (G : GroundGeneric Q (Refines order)) (refl : ∀ p ∈ Q, Refines order p p)

/-- The generic filter itself has a ground name. Its interpreted members
are exactly the check names of the conditions selected by the filter. -/
theorem generic_filter_set (one : V) :
    ∃ F : GenericExtension trans G refl, ∀ z, z ∈ F ↔ ∃ p, G.holds p ∧ z = check trans G refl one p := by
  have encoded : ℒₛₑₜ-function₁[V] (fun p : V => (⟨checkName one p,p⟩ₖ : V)) :=
    DefinableFunction₂.comp (F := kpair) (checkName_definable one) (DefinableFunction.projection 0)
  let name := repl (fun p : V => (⟨checkName one p,p⟩ₖ : V)) encoded Q
  let N := genericNameModel trans G refl
  refine ⟨N.val name,fun z => (N.members z name).trans ?_⟩
  constructor
  · rintro ⟨a,p,hit,hp,eq⟩
    obtain ⟨q,_,coord⟩ := (repl_spec encoded).mp hit
    obtain ⟨first,second⟩ := kpair_inj coord
    subst q
    subst a
    exact ⟨p,hp,eq.symm⟩
  · rintro ⟨p,hp,rfl⟩
    exact ⟨checkName one p,p,(repl_spec encoded).mpr ⟨p,G.condition _ hp,rfl⟩,hp,rfl⟩

/-- In the quotient, the union of the generic conditions enumerates the
ground carrier. The two families of dense sets cover all domain indices
and all requested values, including the ground's nonstandard ones. -/
theorem generic_carrier_enumeration {θ : Ordinal V} {X : V} (closed : (∀ β < θ, β.succ < θ))
    (positive : (0 : V) ∈ θ.val) (pop : IsNonempty X) (hQ : Q = historySpace θ.val X)
    (orderReads : ∀ p ∈ Q, ∀ q ∈ Q, Refines order p q ↔ q ⊆ p)
    (topIn : one ∈ Q) (top : ∀ p ∈ Q, Refines order p one) :
    letI := generic_extension_zf trans G refl topIn top
    ∃ g ∈ (check trans G refl one X) ^ (check trans G refl one θ.val), range g = check trans G refl one X := by
  letI := generic_extension_zf trans G refl topIn top
  let M := GenericExtension trans G refl
  let j := checkEmbedding trans G refl topIn top
  let f := j.toEmbedding
  obtain ⟨F,filter⟩ := generic_filter_set trans G refl one
  have piece {p : V} (hp : G.holds p) : ∃ l ∈ θ.val, p ∈ X ^ l := mem_historySpace.mp (hQ ▸ G.condition _ hp)
  have defR : ℒₛₑₜ-relation[V] (Refines order) := by unfold Refines; definability
  obtain ⟨x₀,hx₀⟩ := pop.nonempty
  apply Exists.intro (⋃ˢ F)
  apply OpenTuring.SetTheory.Choice.union_surjects
  · intro q hq
    obtain ⟨p,hp,rfl⟩ := (filter q).mp hq
    obtain ⟨l,hl,fn⟩ := piece hp
    have mapped := j.map_function fn
    have dom := domain_eq_of_mem_function mapped
    have sub : l ⊆ θ.val := θ.ordinal.toIsTransitive.transitive l hl
    exact ⟨dom.symm ▸ j.map_subset sub,dom.symm ▸ mapped⟩
  · intro a ha b hb
    obtain ⟨p,hp,rfl⟩ := (filter a).mp ha
    obtain ⟨q,hq,rfl⟩ := (filter b).mp hb
    obtain ⟨r,hr,rp,rq⟩ := G.directed hp hq
    exact ⟨f r,(filter _).mpr ⟨r,hr,rfl⟩,j.map_subset ((orderReads r (G.condition _ hr) p (G.condition _ hp)).mp rp),
      j.map_subset ((orderReads r (G.condition _ hr) q (G.condition _ hq)).mp rq)⟩
  · intro z hz
    obtain ⟨i,hi,rfl⟩ := (j.mem_image z θ.val).mp hz
    have d : ℒₛₑₜ-predicate[V] (fun p => i ∈ domain p) := by definability
    obtain ⟨p,hp,hit⟩ := G.meets_predicate _ d fun p hp => by
      obtain ⟨q,hq,pq,dom,_⟩ := OpenTuring.SetTheory.Choice.extend_surjection_condition closed (hQ ▸ hp) hi hx₀
      have member : q ∈ Q := hQ.symm ▸ hq
      exact ⟨q,member,(orderReads q member p hp).mpr pq,dom⟩
    obtain ⟨l,hl,fn⟩ := piece hp
    have mapped := j.map_function fn
    have inL : i ∈ l := domain_eq_of_mem_function fn ▸ hit
    exact ⟨f p,(filter _).mpr ⟨p,hp,rfl⟩,(domain_eq_of_mem_function mapped).symm ▸ (j.mem_iff i l).mpr inL⟩
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := (j.mem_image z X).mp hz
    have d : ℒₛₑₜ-predicate[V] (fun p => x ∈ range p) := by definability
    obtain ⟨p,hp,hit⟩ := G.meets_predicate _ d fun p hp => by
      obtain ⟨q,hq,pq,_,ran⟩ := OpenTuring.SetTheory.Choice.extend_surjection_condition closed (hQ ▸ hp) positive hx
      have member : q ∈ Q := hQ.symm ▸ hq
      exact ⟨q,member,(orderReads q member p hp).mpr pq,ran⟩
    obtain ⟨i,entry⟩ := mem_range_iff.mp hit
    have pair : (⟨f i,f x⟩ₖ : M) ∈ f p := j.map_kpair i x ▸ (j.mem_iff _ _).mpr entry
    exact ⟨f p,(filter _).mpr ⟨p,hp,rfl⟩,mem_range_of_kpair_mem pair⟩

end OpenTuring.SetTheory.Forcing
