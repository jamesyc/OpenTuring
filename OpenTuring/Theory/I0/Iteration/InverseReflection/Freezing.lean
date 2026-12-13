module
public import OpenTuring.SetTheory.Choice.CodedOrdinalCover
public import OpenTuring.SetTheory.Choice.CoveredSuccessors
public import OpenTuring.SetTheory.Forcing.CarrierEnumeration

public section

open OpenTuring.SetTheory.Graphs (function_value_entry)
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.Theory.I0.Iteration.InverseReflection
open OpenTuring.SetTheory (MembershipEndEmbedding)
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.Forcing
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- The set of frozen assignments is a set of the ground model. Its
enumeration may have nonstandard finite length. -/
@[expose] def FiniteSupport (p : V) : Prop := ∃ f : V, Seq f ∧ lh f ∈ (ω : V) ∧ range f = p

private theorem finiteSupport_definable : ℒₛₑₜ-predicate[V] FiniteSupport := by unfold FiniteSupport; definability

private theorem finite_empty : FiniteSupport (∅ : V) := by
  exact ⟨∅,by simp,by simp,by simp⟩

private theorem FiniteSupport.insert {p : V} (finite : FiniteSupport p) (e : V) : FiniteSupport (insert e p) := by
  obtain ⟨f,seq,len,rangeEq⟩ := finite
  refine ⟨f ⁀' e,seq.seqCons e,Seq.lh_seqCons e seq ▸ ω_succ_closed len,mem_ext_iff.mpr fun x => ?_⟩
  rw [mem_insert,← rangeEq,mem_range_iff,mem_range_iff]
  constructor
  · rintro ⟨i,edge⟩
    rcases kpair_mem_seqCons_iff.mp edge with ⟨_,eq⟩ | old
    · exact .inl eq
    · exact .inr ⟨i,old⟩
  · rintro (eq | ⟨i,edge⟩)
    · rw [eq]; exact ⟨_,Seq.mem_seqCons f e⟩
    · exact ⟨i,Seq.subset_seqCons f e _ edge⟩

noncomputable def freezingPoset (A C E : V) : V :=
  sep (℘ (A ×ˢ C)) (fun p => FiniteSupport p ∧ ∃ k ∈ E, p ⊆ k) (by
    have := finiteSupport_definable (V := V)
    definability)

theorem mem_freezingPoset {A C E p : V} : p ∈ freezingPoset A C E ↔ p ⊆ A ×ˢ C ∧ FiniteSupport p ∧ ∃ k ∈ E, p ⊆ k := by
  change p ∈ sep _ _ _ ↔ _
  rw [mem_sep_iff,mem_power_iff]

theorem freezing_top {A C E : V} (live : IsNonempty E) : (∅ : V) ∈ freezingPoset A C E :=
  mem_freezingPoset.mpr ⟨empty_subset _,finite_empty,live.nonempty.choose,live.nonempty.choose_spec,empty_subset _⟩

theorem freeze_entry {A C E p k x y : V} (fn : k ∈ C ^ A) (admitted : k ∈ E) (finite : FiniteSupport p)
    (included : p ⊆ k) (edge : (⟨x,y⟩ₖ : V) ∈ k) :
    insert (⟨x,y⟩ₖ : V) p ∈ freezingPoset A C E := by
  have sub : insert (⟨x,y⟩ₖ : V) p ⊆ k := fun z hz => (mem_insert.mp hz).elim (fun eq => eq.symm ▸ edge) (included z)
  exact mem_freezingPoset.mpr ⟨subset_trans sub (subset_prod_of_mem_function fn),finite.insert _,k,admitted,sub⟩

section Generic
variable {A C E : V}
variable (G : GroundGeneric (freezingPoset A C E) (Refines (extensionOrder (freezingPoset A C E))))
variable (functions : ∀ k ∈ E, k ∈ C ^ A)
include functions

/-- Every source value gets a frozen assignment. -/
theorem freeze_source {x : V} (hx : x ∈ A) : ∃ p, G.holds p ∧ ∃ y, (⟨x,y⟩ₖ : V) ∈ p := by
  apply G.meets_predicate _ (by definability)
  intro p hp
  obtain ⟨_,finite,k,ok,included⟩ := mem_freezingPoset.mp hp
  have fn := functions k ok
  let y := value k x
  have present := freeze_entry fn ok finite included (function_value_entry fn hx)
  exact ⟨_,present,extensionOrder_iff.mpr ⟨present,hp,fun _ h => mem_insert.mpr (.inr h)⟩,y,mem_insert.mpr (.inl rfl)⟩

/-- The generic partial assignments assemble into a set graph in the
generic model. Each graph entry is still read from an actual ground
tower, with every finite group of entries jointly compatible. -/
theorem generic_freezing_graph (live : IsNonempty E) :
    let top := freezing_top (A := A) (C := C) live
    let trans := extensionOrder_trans (freezingPoset A C E)
    let refl := extensionOrder_refl (freezingPoset A C E)
    let greatest := fun p (hp : p ∈ (freezingPoset A C E)) => extensionOrder_iff.mpr ⟨hp,top,empty_subset p⟩
    letI := generic_extension_zf trans G refl top greatest
    let inc := (checkEmbedding trans G refl top greatest).toEmbedding
    ∃ f ∈ (inc C) ^ (inc A), ∀ x y, (⟨inc x,inc y⟩ₖ : GenericExtension trans G refl) ∈ f ↔
      ∃ p, G.holds p ∧ (⟨x,y⟩ₖ : V) ∈ p := by
  let top := freezing_top (A := A) (C := C) live
  let trans := extensionOrder_trans (freezingPoset A C E)
  let refl := extensionOrder_refl (freezingPoset A C E)
  let greatest := fun p (hp : p ∈ (freezingPoset A C E)) => extensionOrder_iff.mpr ⟨hp,top,empty_subset p⟩
  letI := generic_extension_zf trans G refl top greatest
  let M := GenericExtension trans G refl
  let j := checkEmbedding trans G refl top greatest
  let inc := j.toEmbedding
  obtain ⟨F,contains⟩ := generic_filter_set trans G refl (∅ : V)
  let f := ⋃ˢ F
  have entries (z : M) : z ∈ f ↔ ∃ p, G.holds p ∧ ∃ x ∈ p, z = inc x := by
    constructor
    · intro h
      obtain ⟨q,hq,zq⟩ := mem_sUnion_iff.mp h
      obtain ⟨p,hp,rfl⟩ := (contains q).mp hq
      obtain ⟨x,hx,same⟩ := (j.mem_image_iff z p).mp zq
      exact ⟨p,hp,x,hx,same⟩
    · rintro ⟨p,hp,x,hx,rfl⟩
      exact mem_sUnion_iff.mpr ⟨inc p,(contains _).mpr ⟨p,hp,rfl⟩,(j.mem_iff _ _).mpr hx⟩
  have read (x y : V) : (⟨inc x,inc y⟩ₖ : M) ∈ f ↔ ∃ p, G.holds p ∧ (⟨x,y⟩ₖ : V) ∈ p := by
    rw [← j.map_kpair,entries]
    constructor
    · rintro ⟨p,hp,z,hz,eq⟩
      exact ⟨p,hp,(inc.injective eq).symm ▸ hz⟩
    · rintro ⟨p,hp,edge⟩
      exact ⟨p,hp,_,edge,rfl⟩
  refine ⟨f,mem_function.intro ?_ ?_,read⟩
  · intro z hz
    obtain ⟨p,hp,x,hx,rfl⟩ := (entries z).mp hz
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_prod_iff.mp ((mem_freezingPoset.mp (G.condition p hp)).1 x hx)
    exact mem_prod_iff.mpr ⟨inc a,(j.mem_iff _ _).mpr ha,inc b,(j.mem_iff _ _).mpr hb,j.map_kpair _ _⟩
  · intro x hx
    obtain ⟨a,ha,rfl⟩ := (j.mem_image_iff x A).mp hx
    obtain ⟨p,hp,b,edge⟩ := freeze_source G functions ha
    refine ⟨inc b,(read a b).mpr ⟨p,hp,edge⟩,fun y other => ?_⟩
    obtain ⟨q,hq,z,hz,eq⟩ := (entries _).mp other
    obtain ⟨u,_,v,_,rfl⟩ := mem_prod_iff.mp ((mem_freezingPoset.mp (G.condition q hq)).1 z hz)
    rw [j.map_kpair] at eq
    obtain ⟨same,eqY⟩ := kpair_inj eq
    have au : a = u := inc.injective same
    subst u
    obtain ⟨d,hd,dp,dq⟩ := G.directed hp hq
    obtain ⟨k,hk,included⟩ := (mem_freezingPoset.mp (G.condition d hd)).2.2
    letI := IsFunction.of_mem (functions k hk)
    have joint := IsFunction.unique (included _ ((extensionOrder_iff.mp dq).2.2 _ hz))
      (included _ ((extensionOrder_iff.mp dp).2.2 _ edge))
    exact eqY.trans (congrArg inc joint)

end Generic
end OpenTuring.Theory.I0.Iteration.InverseReflection
