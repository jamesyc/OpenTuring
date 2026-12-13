module
public import OpenTuring.SetTheory.Graphs.BoundedRelation
public import OpenTuring.Theory.I0.Iteration.Forcing.Rank.RankGraphTransfer
public import OpenTuring.Theory.I0.Iteration.Forcing.Rank.RankHistoryNames
public import OpenTuring.Theory.I0.Iteration.Forcing.Rank.RankHull

@[expose] public section


open OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory.Graphs (function_value_entry)

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.SetTheory.Forcing.RankForcing.StageEmbedding
open OpenTuring.Theory.I0.Iteration
open OpenTuring.SetTheory (MembershipEndEmbedding)
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.FirstOrder.MembershipFragment (Formula)
open OpenTuring.SetTheory.Coding.SetElementarity (domainMem)
open OpenTuring.SetTheory.Graphs (pair_components_in)
open OpenTuring.SetTheory.Rank (cumulativeLevel cumulativeLevel_mono mem_cumulativeLevel)
open OpenTuring.SetTheory.Graphs
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {C D : Stage V} (J : StageEmbedding C D)

private theorem domain_rank (θ : Ordinal V) {a : V} (inside : a ∈ cumulativeLevel θ.val) : domain a ∈ cumulativeLevel θ.val := by
  obtain ⟨b,hb,sub⟩ := (mem_cumulativeLevel θ).mp inside
  let β := (θ.ordinal.of_mem hb).toOrdinal
  refine (mem_cumulativeLevel θ).mpr ⟨b,hb,fun x hx => ?_⟩
  obtain ⟨y,edge⟩ := mem_domain_iff.mp hx
  exact (pair_components_in (OpenTuring.SetTheory.Rank.level_transitive β) (sub _ edge)).1

private theorem same_function {W : Type} [SetStructure W] [Nonempty W] [W↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    {A B C f g : W} (hf : f ∈ B ^ A) (hg : g ∈ C ^ A)
    (joint : ∀ x ∈ A, ∃ y, (⟨x,y⟩ₖ : W) ∈ f ∧ (⟨x,y⟩ₖ : W) ∈ g) : f = g := by
  let both := range f ∪ range g
  have lf : f ∈ both ^ A := mem_function_of_mem_function_of_subset (mem_function_range_of_mem_function hf) (subset_union_left _ _)
  have rg : g ∈ both ^ A := mem_function_of_mem_function_of_subset (mem_function_range_of_mem_function hg) (subset_union_right _ _)
  apply function_ext lf rg
  intro x hx y _ edge
  obtain ⟨z,hit,there⟩ := joint x hx
  let := IsFunction.of_mem hf
  exact IsFunction.unique hit edge ▸ there

/-- Checked indices below a fixed limit rank are represented by the
same raw names in both rank structures. -/
theorem fixed_index_names (θ μ : Ordinal V) (pool : C.names.val = cumulativeLevel θ.val)
    (below : μ ≤ θ) (cl : OpenTuring.SetTheory.Rank.SuccClosed μ)
    (fixed : ∀ x : C.Point, x.val ∈ cumulativeLevel μ.val → (J.map x).val = x.val)
    {i : V} (small : i ∈ μ.val) :
    ∀ t ∈ insert i i, ∃ n : C.Name, n.val = checkName ∅ t ∧ (J.mapName n).val = checkName ∅ t := by
  intro t ht
  have inMu : t ∈ μ.val := (mem_insert.mp ht).elim (fun e => e.symm ▸ small)
    (fun h => μ.ordinal.toIsTransitive.transitive i small t h)
  have rank := check_in_limit μ cl (OpenTuring.SetTheory.Rank.ordinal_subset_level μ t inMu)
  let n : C.Name := ⟨_,pool.symm ▸ cumulativeLevel_mono below _ rank⟩
  exact ⟨n,rfl,fixed (C.includeName n) rank⟩

variable (ct : (∅ : V) ∈ C.conditions.val) (cTop : ∀ p ∈ C.conditions.val, Refines C.order.val p ∅)
variable (dt : (∅ : V) ∈ D.conditions.val) (dTop : ∀ p ∈ D.conditions.val, Refines D.order.val p ∅)

include ct cTop in
/-- A short target history whose pointwise values are lifted evaluations
of a single ground sequence of labels belongs to the lifted image. The
source history name has a uniform rank bound from the domain of the
original state-space name. -/
theorem reconstruct_history (L : C.Value → D.Value)
    (atName : ∀ a : C.Name, L (C.eval a) = D.eval (J.mapName a))
    (elem : ∀ {n : Nat} (φ : Formula n) (v : Fin n → C.Value), φ.eval (domainMem C.images) v ↔ φ.eval (domainMem D.images) (L ∘ v))
    (θ γ : Ordinal V) (cl : OpenTuring.SetTheory.Rank.SuccClosed θ) (small : γ < θ)
    (pool : C.names.val = cumulativeLevel θ.val) (forcingSmall : C.conditions.val ∈ C.names.val)
    (a : C.Name) (i : Ordinal V) (early : i ≤ γ) {s : V} (labels : s ∈ (domain a.val) ^ i.val)
    (indices : ∀ t ∈ insert i.val i.val, ∃ n : C.Name, n.val = checkName ∅ t ∧ (J.mapName n).val = checkName ∅ t)
    {X h : D.Extension}
    (fn : letI := generic_extension_zf D.trans D.generic D.refl dt dTop
      h ∈ X ^ (check D.trans D.generic D.refl ∅ i.val))
    (hits : letI := generic_extension_zf D.trans D.generic D.refl dt dTop
      ∀ n ∈ i.val, ∃ b : C.Name, b.val = value s n ∧ (⟨check D.trans D.generic D.refl ∅ n,(D.eval (J.mapName b)).val⟩ₖ : D.Extension) ∈ h) :
    ∃ t : C.Name, (L (C.eval t)).val = h := by
  let := generic_extension_zf C.trans C.generic C.refl ct cTop
  let := generic_extension_zf D.trans D.generic D.refl dt dTop
  let NC := genericNameModel C.trans C.generic C.refl
  let e := checkEmbedding C.trans C.generic C.refl ct cTop
  let e' := checkEmbedding D.trans D.generic D.refl dt dTop
  let B := domain a.val
  have aSmall : a.val ∈ cumulativeLevel θ.val := by rw [← pool]; exact a.property
  have bSmall : B ∈ cumulativeLevel θ.val := domain_rank θ aSmall
  have qSmall : C.conditions.val ∈ cumulativeLevel θ.val := by rw [← pool]; exact forcingSmall
  let T : C.Name := ⟨historyName C.conditions.val ∅ s, pool.symm ▸ historyName_rank θ γ cl small early qSmall bSmall labels⟩
  let bounds : C.Name := ⟨B ×ˢ C.conditions.val,pool.symm ▸ product_in_limit θ cl bSmall qSmall⟩
  obtain ⟨idx,idxC,idxD⟩ := indices i.val (by simp)
  have sourceI : (C.eval idx).val = e.toEmbedding i.val := congrArg NC.val idxC
  have targetI : (L (C.eval idx)).val = e'.toEmbedding i.val :=
    (congrArg Subtype.val (atName idx)).trans (congrArg (genericNameModel D.trans D.generic D.refl).val idxD)
  have entries (z : C.Extension) : z ∈ (C.eval T).val ↔ ∃ n ∈ i.val, z = (⟨e.toEmbedding n,NC.val (value s n)⟩ₖ : C.Extension) := by
    change z ∈ (genericNameModel C.trans C.generic C.refl).val (historyName C.conditions.val ∅ s) ↔
      ∃ n ∈ i.val, z = (⟨check C.trans C.generic C.refl ∅ n,(genericNameModel C.trans C.generic C.refl).val (value s n)⟩ₖ : C.Extension)
    simpa only [domain_eq_of_mem_function labels] using historyName_value C.trans C.generic C.refl ct cTop s z
  have oldEdge (n : V) (hn : n ∈ i.val) := (entries _).mpr ⟨n,hn,rfl⟩
  have sf : (C.eval T).val ∈ (C.eval bounds).val ^ (C.eval idx).val := by
    rw [sourceI]
    apply mem_function.intro
    · intro z hz
      obtain ⟨n,hn,rfl⟩ := (entries z).mp hz
      exact mem_prod_iff.mpr ⟨_,(e.mem_iff _ _).mpr hn,_,(NC.full_name B _).mpr
        ⟨value s n,(mem_of_mem_functions labels (function_value_entry labels hn)).2,rfl⟩,rfl⟩
    · intro x hx
      obtain ⟨n,hn,rfl⟩ := (e.mem_image_iff x i.val).mp hx
      refine ⟨_,oldEdge n hn, fun y hy => ?_⟩
      obtain ⟨m,_,same⟩ := (entries _).mp hy
      obtain ⟨first,last⟩ := kpair_inj same
      exact last.trans (congrArg (fun u => NC.val (value s u)) (e.toEmbedding.injective first).symm)
  have sTr := pool_transitive C.namesTransitive C.trans C.generic C.refl
  have tTr := pool_transitive D.namesTransitive D.trans D.generic D.refl
  have mapped := elementarity_functions sTr tTr L elem (C.eval T) (C.eval idx) (C.eval bounds) sf
  rw [targetI] at mapped
  refine ⟨T,same_function mapped fn fun x hx => ?_⟩
  obtain ⟨n,hn,rfl⟩ := (e'.mem_image_iff x i.val).mp hx
  obtain ⟨key,keyC,keyD⟩ := indices n (mem_insert.mpr (.inr hn))
  obtain ⟨b,bval,edge⟩ := hits n hn
  have edgeC : (⟨(C.eval key).val,(C.eval b).val⟩ₖ : C.Extension) ∈ (C.eval T).val := by
    change (⟨NC.val key.val,NC.val b.val⟩ₖ : C.Extension) ∈ _
    rw [keyC,bval]
    exact oldEdge n hn
  have edgeD := elementarity_edge sTr tTr L elem (C.eval T) (C.eval key) (C.eval b) edgeC
  have read : (L (C.eval key)).val = e'.toEmbedding n :=
    (congrArg Subtype.val (atName key)).trans (congrArg (genericNameModel D.trans D.generic D.refl).val keyD)
  rw [read,atName b] at edgeD
  exact ⟨_,edgeD,edge⟩

end OpenTuring.SetTheory.Forcing.RankForcing.StageEmbedding
