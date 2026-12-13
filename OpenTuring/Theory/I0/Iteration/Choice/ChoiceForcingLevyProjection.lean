module
public import OpenTuring.Theory.I0.Iteration.Choice.ChoiceForcingLevyClosure
public import OpenTuring.SetTheory.Forcing.Rank.Projection

public section

open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory.Choice (compose_onto subset_retraction)

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.SetTheory.Forcing
open OpenTuring.Theory.I0.Iteration
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.OrdinalChoice OpenTuring.SetTheory.Graphs

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private theorem small_subset {γ A B : V} (zero : (0 : V) ∈ γ) (small : SmallDomain γ B) (sub : A ⊆ B) :
    SmallDomain γ A := by
  by_cases pop : IsNonempty A
  · obtain ⟨i,hi,f,fn,onto⟩ := small
    obtain ⟨q,qf,qo⟩ := subset_retraction sub pop
    exact ⟨i,hi,compose f q,compose_function fn qf,compose_onto qf onto qo⟩
  · have empty : A = ∅ := Classical.byContradiction (fun ne => pop (ne_empty_iff_isNonempty.mp ne))
    rw [empty]
    exact ⟨∅,zero,∅,by simp,by simp⟩

private theorem small_union (γ : Ordinal V) (reg : RegularLength γ.val) (naturals : (ω : V) ⊆ γ.val)
    (dc : ∀ α : Ordinal V, α < γ → HistoryChoice α.val) {A B : V} (a : SmallDomain γ.val A) (b : SmallDomain γ.val B) :
    SmallDomain γ.val (A ∪ B) := by
  classical
  let row (i : V) := if i = (0 : V) then A else B
  have defR : ℒₛₑₜ-function₁[V] row := by
    let R (z i : V) := (i = 0 ∧ z = A) ∨ (i ≠ 0 ∧ z = B)
    have d : ℒₛₑₜ-relation[V] R := by unfold R; definability
    exact d.of_iff fun v => by by_cases h : v 1 = 0 <;> simp [row,R,h]
  let two := (IsOrdinal.nat (ofNat_mem_ω (V := V) 2)).toOrdinal
  have below : two < γ := naturals _ (ofNat_mem_ω 2)
  have each (i : V) (_ : i ∈ two.val) : SmallDomain γ.val (row i) := by
    by_cases eq : i = 0
    · simpa [row,eq] using a
    · simpa [row,eq] using b
  have equal : (⋃ˢ repl row defR two.val) = A ∪ B := by
    apply mem_ext_iff.mpr
    intro z
    constructor
    · intro hz
      obtain ⟨T,hT,found⟩ := mem_sUnion_iff.mp hz
      obtain ⟨i,_,rfl⟩ := (repl_spec defR).mp hT
      by_cases eq : i = 0
      · exact mem_union_iff.mpr (.inl (by simpa [row,eq] using found))
      · exact mem_union_iff.mpr (.inr (by simpa [row,eq] using found))
    · intro hz
      have left : (0 : V) ∈ two.val := mem_succ_iff.mpr (.inr zero_mem_one)
      have right : (1 : V) ∈ two.val := mem_succ_self (1 : V)
      rcases mem_union_iff.mp hz with hz | hz
      · exact mem_sUnion_iff.mpr ⟨A,(repl_spec defR).mpr ⟨0,left,by simp [row]⟩,hz⟩
      · exact mem_sUnion_iff.mpr ⟨B,(repl_spec defR).mpr ⟨1,right,by simp [row,Ne.symm SetTheory.zero_ne_one]⟩,hz⟩
  exact equal ▸ small_indexed_union reg (naturals _ zero_mem_ω) below (dc two below) row defR each

theorem levy_widen {γ X Y p : V} (sub : X ⊆ Y) (hp : p ∈ levy γ X) : p ∈ levy γ Y := by
  obtain ⟨bounded,fn,small,works⟩ := mem_levy.mp hp
  refine mem_levy.mpr ⟨fun z hz => ?_,fn,small,works⟩
  obtain ⟨u,hu,v,hv,rfl⟩ := mem_prod_iff.mp (bounded z hz)
  obtain ⟨i,hi,x,hx,rfl⟩ := mem_prod_iff.mp hu
  exact mem_prod_iff.mpr ⟨_,kpair_mem_iff.mpr ⟨hi,sub _ hx⟩,v,mem_sUnion_iff.mpr ⟨x,sub _ hx,works i x v hz⟩,rfl⟩

theorem levy_restrict {γ X Y p : V} (zero : (0 : V) ∈ γ) (hp : p ∈ levy γ Y) :
    p ↾ (γ ×ˢ X) ∈ levy γ X := by
  obtain ⟨_,fn,small,works⟩ := mem_levy.mp hp
  letI := fn
  refine mem_levy.mpr ⟨fun z hz => ?_,inferInstance,small_subset zero small ?_,fun i x y edge => works i x y (kpair_mem_restrict_iff.mp edge).1⟩
  · obtain ⟨hit,u,hu,v,rfl⟩ := mem_restrict_iff.mp hz
    obtain ⟨i,hi,x,hx,rfl⟩ := mem_prod_iff.mp hu
    exact kpair_mem_iff.mpr ⟨kpair_mem_iff.mpr ⟨hi,hx⟩,mem_sUnion_iff.mpr ⟨x,hx,works i x v hit⟩⟩
  · rw [domain_restrict_eq]
    exact fun _ h => (mem_inter_iff.mp h).1

/-- Extend a large collapse condition while installing a stronger
condition at its smaller coordinates. Compatibility is checked on the
common domain. The small-domain union lemma bounds the combined support. -/
theorem levy_amalgamate {γ : Ordinal V} (reg : RegularLength γ.val) (naturals : (ω : V) ⊆ γ.val)
    (dc : ∀ α : Ordinal V, α < γ → HistoryChoice α.val) {X Y p q : V} (sub : X ⊆ Y)
    (hp : p ∈ levy γ.val Y) (hq : q ∈ levy γ.val X) (extendsOld : p ↾ (γ.val ×ˢ X) ⊆ q) :
    p ∪ q ∈ levy γ.val Y ∧ q ⊆ (p ∪ q) ↾ (γ.val ×ˢ X) := by
  obtain ⟨pt,pf,ps,pr⟩ := mem_levy.mp hp
  obtain ⟨qt,qf,qs,qr⟩ := mem_levy.mp hq
  have boundQ := (mem_levy.mp (levy_widen sub hq)).1
  have compatible {i y z : V} (first : (⟨i,y⟩ₖ : V) ∈ p) (last : (⟨i,z⟩ₖ : V) ∈ q) : y = z := by
    have hi := (kpair_mem_iff.mp (qt _ last)).1
    exact IsFunction.unique (hf := qf) (extendsOld _ (kpair_mem_restrict_iff.mpr ⟨first,hi⟩)) last
  have fn : IsFunction (p ∪ q) := by
    apply isFunction_iff.mpr
    apply mem_function.intro
    · intro z hz
      have recorded := (mem_union_iff.mp hz).elim (pt z) (boundQ z)
      obtain ⟨i,_,v,_,rfl⟩ := mem_prod_iff.mp recorded
      exact kpair_mem_iff.mpr ⟨mem_domain_of_kpair_mem hz,mem_range_of_kpair_mem hz⟩
    · intro i hi
      obtain ⟨y,hy⟩ := mem_domain_iff.mp hi
      refine ⟨y,hy,fun z hz => ?_⟩
      rcases mem_union_iff.mp hz with left | right <;> rcases mem_union_iff.mp hy with old | fresh
      · exact IsFunction.unique (hf := pf) left old
      · exact compatible left fresh
      · exact (compatible old right).symm
      · exact IsFunction.unique (hf := qf) right fresh
  refine ⟨mem_levy.mpr ⟨fun z hz => (mem_union_iff.mp hz).elim (pt z) (boundQ z),fn,?_,
    fun i x y hit => (mem_union_iff.mp hit).elim (pr i x y) (qr i x y)⟩,fun z hz => ?_⟩
  · rw [domain_union]
    exact small_union γ reg naturals dc ps qs
  · obtain ⟨i,hi,y,_,rfl⟩ := mem_prod_iff.mp (qt z hz)
    exact kpair_mem_restrict_iff.mpr ⟨mem_union_iff.mpr (.inr hz),hi⟩

/-- Restriction of a generic filter to the small columns is generic,
with exactly the same membership test on each small condition. -/
theorem levy_project_generic {γ : Ordinal V} (reg : RegularLength γ.val) (naturals : (ω : V) ⊆ γ.val)
    (dc : ∀ α : Ordinal V, α < γ → HistoryChoice α.val) {X Y : V} (sub : X ⊆ Y)
    (G : GroundGeneric (levy γ.val Y) (Refines (extensionOrder (levy γ.val Y)))) :
    ∃ H : GroundGeneric (levy γ.val X) (Refines (extensionOrder (levy γ.val X))),
      ∀ q, H.holds q ↔ q ∈ levy γ.val X ∧ G.holds q := by
  let A := γ.val ×ˢ X
  let P := levy γ.val Y
  let Q := levy γ.val X
  let π := functionGraphOver P (fun p => p ↾ A) (by definability)
  have fn : π ∈ Q ^ P := functionGraphOver_function _ _ _ _ fun _ hp => levy_restrict (naturals _ zero_mem_ω) hp
  letI := IsFunction.of_mem fn
  have reads (p : V) (hp : p ∈ P) : value π p = p ↾ A :=
    value_of_entry ((functionGraphOver_apply _ _ _ p _).mpr ⟨hp,rfl⟩)
  obtain ⟨H,law⟩ := G.project fn (extensionOrder_refl Q) (extensionOrder_trans Q)
    (fun p hp r hr strong => by
      rw [reads p hp,reads r hr]
      refine extensionOrder_iff.mpr ⟨levy_restrict (naturals _ zero_mem_ω) hr,levy_restrict (naturals _ zero_mem_ω) hp,fun z hz => ?_⟩
      obtain ⟨old,i,hi,y,rfl⟩ := mem_restrict_iff.mp hz
      exact kpair_mem_restrict_iff.mpr ⟨(extensionOrder_iff.mp strong).2.2 _ old,hi⟩)
    (fun p hp q hq strong => by
      have restricted := (extensionOrder_iff.mp strong).2.2
      rw [reads p hp] at restricted
      obtain ⟨valid,extendsQ⟩ := levy_amalgamate reg naturals dc sub hp hq restricted
      refine ⟨p ∪ q,valid,extensionOrder_iff.mpr ⟨valid,hp,fun _ h => mem_union_iff.mpr (.inl h)⟩,?_⟩
      rw [reads _ valid]
      exact extensionOrder_iff.mpr ⟨levy_restrict (naturals _ zero_mem_ω) valid,hq,extendsQ⟩)
  refine ⟨H,fun q => (law q).trans ?_⟩
  constructor
  · rintro ⟨hq,p,gp,strong⟩
    have hp := G.condition p gp
    have small := (extensionOrder_iff.mp strong).2.2
    rw [reads p hp] at small
    exact ⟨hq,G.weakens gp (levy_widen sub hq) (extensionOrder_iff.mpr ⟨hp,levy_widen sub hq,subset_trans small (restrict_subset p A)⟩)⟩
  · rintro ⟨hq,gq⟩
    refine ⟨hq,q,gq,?_⟩
    rw [reads q (G.condition _ gq)]
    refine extensionOrder_iff.mpr ⟨levy_restrict (naturals _ zero_mem_ω) (G.condition _ gq),hq,?_⟩
    intro z hz
    obtain ⟨i,hi,y,_,rfl⟩ := mem_prod_iff.mp ((mem_levy.mp hq).1 z hz)
    exact kpair_mem_restrict_iff.mpr ⟨hz,hi⟩

end OpenTuring.SetTheory.Forcing
