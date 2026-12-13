module
public import OpenTuring.Theory.I0.Iteration.InverseReflection.Agreement
public import OpenTuring.Theory.I0.Iteration.InverseReflection.StageGeometry

public section

open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.Theory.I0.Iteration.InverseReflection
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.FirstOrder.MembershipFragment (Elementary)
open OpenTuring.SetTheory.Rank (cumulativeLevel cumulativeLevelDef cumulativeLevel_defines)
open OpenTuring.SetTheory.Graphs OpenTuring.Theory.I0.Iteration
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- The properties retained at every degree of an inverse-limit
refinement. Frozen parameters are supplied as a set. -/
@[expose] def FactorAction (f : V → V) (W C height orbit frozen c : V) : Prop :=
  f W = W ∧ f C = C ∧ f height = height ∧ (∀ x ∈ frozen, f x = x) ∧
    (∀ x ∈ W, f x ∈ W) ∧ (∀ x ∈ W, ∃ y ∈ W, x ∈ f y) ∧
    (∀ t ∈ height, f t ∈ height ∧ t ⊆ f t ∧ (c ⊆ t → t ∈ f t) ∧ f (cumulativeLevel t) = cumulativeLevel (f t)) ∧
    ∀ i ∈ (ω : V), f (znth orbit i) = znth orbit (SetTheory.succ i)

@[expose] def actionDef : SetTheorySemisentence 7 :=
  “k c W C height orbit frozen. !value.dfn W k W ∧ !value.dfn C k C ∧ !value.dfn height k height ∧
    (∀ x ∈ frozen, !value.dfn x k x) ∧ (∀ x ∈ W, ∃ y ∈ W, !value.dfn y k x) ∧
    (∀ x ∈ W, ∃ y ∈ W, ∃ z, !value.dfn z k y ∧ x ∈ z) ∧
    (∀ t ∈ height, ∃ u ∈ height, !value.dfn u k t ∧ !isSubsetOf t u ∧ (!isSubsetOf c t → t ∈ u) ∧
      ∃ l m, !cumulativeLevelDef l t ∧ !cumulativeLevelDef m u ∧ !value.dfn m k l) ∧
    ∃ N, !isω N ∧ ∀ i ∈ N, ∃ n x y, !succ.dfn n i ∧ !znth.dfn x orbit i ∧ !znth.dfn y orbit n ∧ !value.dfn y k x”

theorem action_defines : Defined (fun v : Fin 7 → V =>
    FactorAction (value (v 0)) (v 2) (v 3) (v 4) (v 5) (v 6) (v 1)) actionDef := by
  exact .mk fun v => by simp [actionDef,FactorAction,value.defined.iff,Subset.defined_isSubsetOf.iff,cumulativeLevel_defines.iff,
    ω.defined.iff,succ.defined.iff,znth.defined.iff,Matrix.comp_vecCons',Function.comp_def,Matrix.vec_single_eq_const,eq_comm]

private noncomputable def parameters (W C height orbit frozen : V) : V := ⟨⟨W,C⟩ₖ,⟨height,⟨orbit,frozen⟩ₖ⟩ₖ⟩ₖ

private def extraDef : SetTheorySemisentence 3 :=
  “k c p. ∃ l r t W C z o F, !kpair.dfn p l r ∧ !kpair.dfn l W C ∧ !kpair.dfn r z t ∧
    !kpair.dfn t o F ∧ !actionDef k c W C z o F”

private theorem extra_eval (k c W C height orbit frozen : V) :
    extraDef.Evalb ![k,c,parameters W C height orbit frozen] ↔ FactorAction (value k) W C height orbit frozen c := by
  simp [extraDef,parameters,kpair.defined.iff,kpair_iff,action_defines.iff,Matrix.comp_vecCons',Function.comp_def,Matrix.vec_single_eq_const]

/-- A fixed ordinal at or above the critical point would bound the
entire critical orbit. Internal induction makes the argument valid also
for nonstandard orbit indices. -/
theorem moves_above_critical {j : V → V} (elementary : Elementary (· ∈ ·) j)
    {κ height s : V} (oh : IsOrdinal height) (seq : Seq s) (len : lh s = (ω : V))
    (first : znth s 0 = κ) (step : ∀ n ∈ (ω : V), j (znth s n) = znth s (SetTheory.succ n))
    (sup : ⋃ˢ range s = height) (ord : ∀ t ∈ height, IsOrdinal (j t)) (extent : ∀ t ∈ height, t ⊆ j t) :
    ∀ t ∈ height, κ ⊆ t → t ∈ j t := by
  intro t ht kt
  apply lt_of_le_of_ne (show (oh.of_mem ht).toOrdinal ≤ (ord t ht).toOrdinal from extent t ht)
  intro same
  have fixed : j t = t := (congrArg Ordinal.val same).symm
  have low : ∀ n ∈ (ω : V), znth s n ⊆ t := by
    apply naturalNumber_induction (fun n => znth s n ⊆ t) (by definability)
    · rw [first]; exact kt
    · intro n hn ih
      have mapped := (SetTheoryMap.relation elementary Subset.defined_isSubsetOf ![znth s n,t]).mp ih
      change j (znth s n) ⊆ j t at mapped
      rwa [fixed,step n hn] at mapped
  have atHeight : height ⊆ t := by
    intro x hx
    obtain ⟨y,hy,xy⟩ := mem_sUnion_iff.mp (sup.symm ▸ hx)
    obtain ⟨n,entry⟩ := mem_range_iff.mp hy
    exact low n (len ▸ seq.lt_lh_of_mem entry) x ((seq.znth_eq_of_mem entry).symm ▸ xy)
  exact mem_irrefl t (atHeight t ht)

/-- A chart-local square root simultaneously preserves the frozen part
of the ladder, shifts the orbit, and moves every ordinal in its active
interval. Agreeing on a designated sequence and hitting a target do not
consume another reserve stage. -/
theorem root_with_policy {j : V → V} (elem : Elementary (· ∈ ·) j)
    {D W C height orbit frozen g q κ β tests B : V}
    (fixD : j D = D) (base : FactorAction j W C height orbit frozen κ) (freeze : j frozen = frozen)
    (fn : g ∈ W ^ W) (lower : ∀ x ∈ W, value g x = j x) (subsets : ∀ d ∈ W, ∀ a ⊆ d, a ∈ W)
    (chart : q ∈ D ^ (℘ W)) (onto : range q = D) (wd : W ⊆ D) (gD : g ∈ D)
    (nat : ∀ i ∈ (ω : V), j i = i) (ord : IsOrdinal κ) (rankIn : cumulativeLevel κ ⊆ D)
    (critIn : κ ∈ D) (moves : κ ∈ j κ) (fixed : ∀ u ∈ κ, u ∈ D ∧ j u = u)
    (below : β ∈ κ) (sIn : tests ∈ D) (seq : Seq tests) (bIn : B ∈ D) (transitive : IsTransitive D)
    (Wmem : W ∈ D) (Cmem : C ∈ D) (Hmem : height ∈ D) (frozenIn : frozen ⊆ D)
    (ranks : ∀ t ∈ height, cumulativeLevel t ∈ D) (terms : ∀ n ∈ (ω : V), znth orbit n ∈ D) :
    ∃ c ∈ κ, ∃ k, β ∈ c ∧ CriticalFactor D c k ∧ value k c = κ ∧ value k (k ↾ W) = g ∧ (k ↾ W) ∈ D ∧ FactorAction (value k) W C height orbit frozen c ∧
      (∃ pre ∈ D, value k pre = B) ∧ ∀ i ∈ (ω : V), i ∈ lh tests → value k (znth tests i) = j (znth tests i) := by
  obtain ⟨jW,jC,jH,fz,lowerMap,cofinal,ordered,shift⟩ := base
  let par := parameters W C height orbit frozen
  have available (h : V) (_ : h ∈ D ^ D) (reads : ∀ x ∈ D, value h x = j x) : extraDef.Evalb ![h,κ,j par] := by
    have pair (x y : V) : j (⟨x,y⟩ₖ : V) = ⟨j x,j y⟩ₖ := SetTheoryMap.preservesFunction elem kpair.defined ![x,y]
    have image : j par = parameters W C height (j orbit) frozen := by simp only [par,parameters,pair,jW,jC,jH,freeze]
    rw [image,extra_eval]
    have atI (i : V) (hi : i ∈ (ω : V)) : znth (j orbit) i = j (znth orbit i) := by
      have eq : j (znth orbit i) = znth (j orbit) (j i) := SetTheoryMap.preservesFunction elem znth.defined ![orbit,i]
      rw [nat i hi] at eq; exact eq.symm
    refine ⟨(reads W Wmem).trans jW,(reads C Cmem).trans jC,(reads height Hmem).trans jH,fun x hx => (reads x (frozenIn x hx)).trans (fz x hx),
      fun x hx => (reads x (wd x hx)).symm ▸ lowerMap x hx,?_,?_,?_⟩
    · intro x hx
      obtain ⟨y,hy,xy⟩ := cofinal x hx
      exact ⟨y,hy,(reads y (wd y hy)).symm ▸ xy⟩
    · intro t ht
      rw [reads t (transitive.transitive height Hmem t ht),reads _ (ranks t ht)]
      exact ordered t ht
    · intro i hi
      rw [atI i hi,atI _ (ω_succ_closed hi),shift i hi]
      exact reads _ (terms _ (ω_succ_closed hi))
  obtain ⟨k,c,root,policy⟩ := enriched_root_from_chart elem fixD jW fn lower subsets cofinal chart onto wd gD nat ord rankIn
    critIn moves fixed below sIn bIn extraDef par available
  obtain ⟨kf,coded,co,ck,bc,change,small,rank,agree,hit,lowIn,square,rise⟩ := root
  obtain ⟨pre,e⟩ := mem_range_iff.mp hit
  letI := IsFunction.of_mem kf
  exact ⟨c,ck,k,bc,⟨co,kf,coded,change,small,rank⟩,rise,square,lowIn,(extra_eval _ _ _ _ _ _ _).mp policy,
    ⟨pre,(mem_of_mem_functions kf e).1,value_of_entry e⟩,
    fun i hi member => agree_on_sequence elem nat transitive kf coded sIn seq agree hi member⟩

end OpenTuring.Theory.I0.Iteration.InverseReflection
