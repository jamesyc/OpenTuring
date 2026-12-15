module
public import OpenTuring.Theory.I0.Iteration.InverseReflection.FixedStage
public import OpenTuring.Theory.I0.Iteration.InverseReflection.FromFamily
public import OpenTuring.Theory.I0.Iteration.InverseReflection.Prescriptions
public import OpenTuring.Theory.I0.Iteration.InverseReflection.RootComparison
public import OpenTuring.Theory.I0.Iteration.InverseReflection.Theta
public import OpenTuring.Theory.I0.Iteration.InverseReflection.Tower

public section

open OpenTuring.SetTheory.Classes (relativeConstructibleStage stages_transitive)

open OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory.Graphs (function_value_entry)

open OpenTuring.SetTheory OpenTuring.SetTheory.Choice
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.Theory.I0.Iteration.InverseReflection
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Coding.AssignmentCode (Domain)

open OpenTuring.SetTheory.Rank (cumulativeLevel cumulativeLevel_mono cumulativeLevel_defines mem_cumulativeLevel)
open OpenTuring.SetTheory.Forcing OpenTuring.FirstOrder.MembershipFragment OpenTuring.SetTheory.RelativeHierarchy
open OpenTuring.Theory.I0.Iteration OpenTuring.SetTheory.Graphs
open OpenTuring.OmegaInterpretation (add add_mem_omega)
attribute [local instance] stageSetStructure
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
theorem stage_zf_of_eq {S T : V} (eq : S = T)
    (target : ∀ live : Nonempty (Domain (fun x y : V => x ∈ y) T),
      letI := live
      (Domain (fun x y : V => x ∈ y) T)↓[ℒₛₑₜ] ⊧* 𝗭𝗙)
    (live : Nonempty (Domain (fun x y : V => x ∈ y) S)) :
    letI := live
    (Domain (fun x y : V => x ∈ y) S)↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := by
  subst T
  exact target live

/-- A stabilized graph is determined by its tower rows, even if its
witness sequences were collected separately. -/
theorem tower_values_unique {W C D rows maps J f rankCuts maps' J' f' : V}
    (e : TowerEvaluation W C D rows maps J f rankCuts)
    (mapsRead : ∀ n ∈ (ω : V), znth maps' n = (towerFactor rows n) ↾ C)
    (fn : J' ∈ W ^ D)
    (reads : ∀ x ∈ D, ∀ y, (⟨x,y⟩ₖ : V) ∈ J' ↔ InverseValue C maps' x y)
    (lift : ∀ x ∈ ℘ D, value f' x = carrierLift W J' x) :
    ∀ x ∈ ℘ D, value f' x = value f x := by
  have same : ∀ n ∈ (ω : V), inversePrefix C maps n = inversePrefix C maps' n := by
    intro n hn
    apply prefix_eq_of_agreement C _ _ n hn
    intro i hi
    have time := (IsOrdinal.ω (V := V)).toIsTransitive.transitive n hn i hi
    rw [e.readsMap i time,mapsRead i time]
  have eq : J' = J := by
    apply mem_ext_iff.mpr
    intro p
    constructor
    · intro hp
      obtain ⟨x,hx,y,_,rfl⟩ := mem_prod_iff.mp (subset_prod_of_mem_function fn _ hp)
      obtain ⟨n,hn,atN⟩ := (reads x hx y).mp hp
      exact (e.stable x hx y).mpr ⟨n,hn,fun m hm nm => (same m hm).symm ▸ atN m hm nm⟩
    · intro hp
      obtain ⟨x,hx,y,_,rfl⟩ := mem_prod_iff.mp (subset_prod_of_mem_function e.lower _ hp)
      obtain ⟨n,hn,atN⟩ := (e.stable x hx y).mp hp
      exact (reads x hx y).mpr ⟨n,hn,fun m hm nm => same m hm ▸ atN m hm nm⟩
  intro x hx
  rw [lift x hx,e.valueOf x hx,eq]

/-- Split the lifted carrier map through the common finite prefix. -/
theorem evaluated_tower_split {W C D rows maps J f rankCuts tail small K g tailCuts n : V}
    (trW : IsTransitive W) (sub : D ⊆ W) (power : C = ℘ W) (hn : n ∈ (ω : V))
    (all : TowerEvaluation W C D rows maps J f rankCuts)
    (rest : TowerEvaluation W C D tail small K g tailCuts)
    (same : ∀ i ∈ (ω : V), znth maps (add n i) = znth small i)
    (cover : ∀ y ∈ W, ∃ d ∈ D, y ∈ value J d) :
    ∀ x ∈ ℘ D, value f x = value (inversePrefix C maps n) (value g x) := by
  have wc : W ⊆ C := fun x hx => power.symm ▸ mem_power_iff.mpr (trW.transitive x hx)
  have dc := subset_trans sub wc
  have subsets (d : V) (hd : d ∈ D) (a : V) (ad : a ⊆ d) : a ∈ D := by
    obtain ⟨i,hi,clip⟩ := rest.cutCover d hd
    exact rest.cutSubsets i hi a (subset_trans ad clip)
  have mono (a : V) (ha : a ∈ D) (b : V) (hb : b ∈ D) : a ⊆ b → value K a ⊆ value K b :=
    (inverse_test dc rest.system (mem_function_of_mem_function_of_subset rest.lower wc) rest.stable
      (Subset.defined_isSubsetOf (V := V)).to_definable rest.substep ha hb).mp
  have inter (a : V) (ha : a ∈ D) (b : V) (hb : b ∈ D) : value K (a ∩ b) = value K a ∩ value K b :=
    inverse_inter dc rest.system rest.lower rest.stable rest.interstep ha hb
      (subsets b hb _ (fun _ hx => (mem_inter_iff.mp hx).2))
  have action (d : V) (hd : d ∈ D) : value J d = value (inversePrefix C maps n) (value K d) :=
    split_stable_value all.system rest.system hn (dc d hd) same
      ((all.stable d hd _).mp (function_value_entry all.lower hd))
      ((rest.stable d hd _).mp (function_value_entry rest.lower hd))
  let P := inversePrefix C maps n
  have pf := prefix_function all.system n hn
  have comp (a : V) (ha : a ∈ ℘ W) (b : V) (hb : b ∈ ℘ W) : a ⊆ b → value P a ⊆ value P b :=
    (prefix_compares all.system (Subset.defined_isSubsetOf (V := V)).to_definable all.substep
      n hn a (power.symm ▸ ha) b (power.symm ▸ hb)).mp
  have preserve (a : V) (ha : a ∈ ℘ W) (b : V) (hb : b ∈ ℘ W) :
      value P (a ∩ b) = value P a ∩ value P b := by
    apply prefix_inter all.system all.interstep n hn a (power.symm ▸ ha) b (power.symm ▸ hb)
    exact power.symm ▸ mem_power_iff.mpr (fun t ht => (mem_power_iff.mp hb) t (mem_inter_iff.mp ht).2)
  intro x hx
  have gx : carrierLift W K x ∈ C := by
    rw [← rest.valueOf x hx]
    exact (mem_of_mem_functions rest.map (function_value_entry rest.map hx)).2
  have into : value P (carrierLift W K x) ⊆ W :=
    mem_power_iff.mp (power ▸ (mem_of_mem_functions pf (function_value_entry pf gx)).2)
  rw [all.valueOf x hx,rest.valueOf x hx]
  exact carrierLift_prefix_split trW sub all.lower rest.lower subsets mono inter (value P) into comp preserve action cover

/-- Evaluated maps preserve carrier membership and fix each lower-rank
name supported below their first cut. -/
theorem evaluated_tower_preserves {W C rows maps J f cuts γ : V} (δ : Ordinal V)
    (closed : OpenTuring.SetTheory.Rank.SuccClosed δ) (trW : IsTransitive W) (power : C = ℘ W)
    (sub : cumulativeLevel δ.val ⊆ W)
    (tower : TowerEvaluation W C (cumulativeLevel δ.val) rows maps J f cuts)
    (cofinal : ∀ x ∈ W, ∃ d ∈ cumulativeLevel δ.val, x ⊆ value J d)
    (γD : γ ∈ cumulativeLevel δ.val) (fixed : γ ⊆ znth cuts 0) :
    value f γ = γ ∧ ∀ x ∈ ℘ (cumulativeLevel δ.val), ∀ y ∈ ℘ (cumulativeLevel δ.val),
      x ∈ y ↔ value f x ∈ value f y := by
  let D := cumulativeLevel δ.val
  have trD := OpenTuring.SetTheory.Rank.level_transitive δ
  have wc : W ⊆ C := fun x hx => power.symm ▸ mem_power_iff.mpr (trW.transitive x hx)
  have dc := subset_trans sub wc
  have fn := mem_function_of_mem_function_of_subset tower.lower wc
  have subsets (d : V) (hd : d ∈ D) (a : V) (ad : a ⊆ d) : a ∈ D := by
    obtain ⟨n,hn,small⟩ := tower.cutCover d hd
    exact tower.cutSubsets n hn a (subset_trans ad small)
  have singletons (a : V) (ha : a ∈ D) : ({a} : V) ∈ D := by
    obtain ⟨b,hb,small⟩ := (mem_cumulativeLevel δ).mp ha
    let o := (δ.ordinal.of_mem hb).toOrdinal
    refine (mem_cumulativeLevel δ).mpr ⟨o.succ.val,closed o (show o < δ from hb),?_⟩
    intro x hx
    rw [OpenTuring.SetTheory.Rank.level_succ o]
    exact mem_power_iff.mpr ((mem_singleton_iff.mp hx).symm ▸ small)
  have subs (a : V) (ha : a ∈ D) (b : V) (hb : b ∈ D) : a ⊆ b → value J a ⊆ value J b :=
    (inverse_test dc tower.system fn tower.stable (Subset.defined_isSubsetOf (V := V)).to_definable tower.substep ha hb).mp
  have mem (a : V) (ha : a ∈ D) (b : V) (hb : b ∈ D) : a ∈ b ↔ value J a ∈ value J b :=
    inverse_test dc tower.system fn tower.stable (R := fun a b : V => a ∈ b) (by definability)
      (fun i hi x hx y hy => (tower.system.compares i hi x hx y hy).2) ha hb
  constructor
  · have gA := mem_power_iff.mpr (trD.transitive γ γD)
    obtain ⟨_,_,read,lower,_,_⟩ := inverse_lift_graph sub trW tower.lower singletons subs mem
    have limit := inverseValue_at tower.system zero_mem_ω (dc _ γD) (fun i hi zi =>
      tower.cutFixed 0 zero_mem_ω i hi zi _ fixed)
    have old := inverseValue_unique ((tower.stable γ γD _).mp (function_value_entry tower.lower γD)) limit
    have start : value (inversePrefix C maps 0) γ = γ := by
      rw [inversePrefix_zero]
      exact value_of_entry (kpair_mem_identity_iff.mpr ⟨dc _ γD,rfl⟩)
    exact (tower.valueOf γ gA).trans ((read γ gA).symm.trans ((lower γ γD (trD.transitive γ γD)).trans (old.trans start)))
  · intro x hx y hy
    rw [tower.valueOf x hx,tower.valueOf y hy]
    exact carrierLift_mem_iff trD trW sub tower.lower singletons subsets subs mem cofinal hx hy

set_option maxHeartbeats 700000 in
/-- Refine a tower after the common prefix has been removed. The old
and new tail graphs agree on every frozen source in the condition, and
the new tail actually hits the requested carrier element. -/
theorem capture_tower_condition {T W C H orbit levels locks cuts names rows degrees p b : V}
    (height δ : Ordinal V) (high : height.val = H) (below : δ ≤ height) (closed : OpenTuring.SetTheory.Rank.SuccClosed height)
    (rank : W = cumulativeLevel height.val) (power : C = ℘ W)
    (ωW : (ω : V) ⊆ W) (ωC : (ω : V) ∈ C)
    (dc : OpenTuring.SetTheory.Choice.PointedDC V) (tower : SupportedTower W C H orbit levels locks cuts names rows)
    (levelSeq : Seq levels) (levelLen : lh levels = (ω : V))
    (cutSeq : Seq cuts) (cutLen : lh cuts = (ω : V)) (cutSup : δ.val = ⋃ˢ range cuts)
    (cutIn : ∀ n ∈ (ω : V), znth cuts n ∈ δ.val)
    (Co : orbit ∈ C) (values : ∀ i ∈ (ω : V), znth orbit i ∈ H)
    (geometry : ∀ d ∈ (ω : V), IsTransitive (znth levels d) ∧ C ∈ znth levels d ∧
      znth locks d = range (levels ↾ d) ∧ (∀ j ∈ d, znth levels j ∈ znth levels d) ∧
      ∃ q ∈ znth levels (SetTheory.succ d), q ∈ (znth levels d) ^ C ∧ range q = znth levels d)
    (upper : ∀ d ∈ (ω : V), znth levels d ⊆ T)
    (full : ∀ d ∈ (ω : V), (2 : V) ∈ d → ∀ live : Nonempty (Domain (fun x y : V => x ∈ y) (znth levels d)),
      letI := live
      (Domain (fun x y : V => x ∈ y) (znth levels d))↓[ℒₛₑₜ] ⊧* 𝗭𝗙)
    (lower : ∀ n ∈ (ω : V), znth degrees n ∈ (ω : V) ∧ (2 : V) ∈ znth degrees n ∧
      towerDegree rows n = SetTheory.succ (znth degrees n))
    (namesIn : ∀ n ∈ (ω : V), znth names n ∈ znth levels 2) (hit : b ∈ C)
    (finite : FiniteSupport p) (entries : p ⊆ (℘ (cumulativeLevel δ.val)) ×ˢ C) :
    let D := cumulativeLevel δ.val
    ∃ rankCuts oldF oldMaps J refined newF newMaps K,
      (∀ n ∈ (ω : V), znth rankCuts n = cumulativeLevel (znth cuts n)) ∧
      TowerEvaluation W C D rows oldMaps J oldF rankCuts ∧
      SupportedTower W C H orbit levels locks cuts names refined ∧
      TowerEvaluation W C D refined newMaps K newF rankCuts ∧
      (∀ x y, (⟨x,y⟩ₖ : V) ∈ p → value newF x = value oldF x) ∧
      ∃ x ∈ ℘ D, value newF x = b := by
  let D := cumulativeLevel δ.val
  let X := znth levels (2 : V)
  have trD := OpenTuring.SetTheory.Rank.level_transitive δ
  have trW : IsTransitive W := rank.symm ▸ OpenTuring.SetTheory.Rank.level_transitive height
  have inc : D ⊆ W := rank.symm ▸ cumulativeLevel_mono below
  have incC : W ⊆ C := fun x hx => power.symm ▸ mem_power_iff.mpr (trW.transitive x hx)
  have cw : W ∈ C := power.symm ▸ self_mem_power W
  have ch : H ∈ C := power.symm ▸ mem_power_iff.mpr (fun x hx =>
    rank.symm ▸ OpenTuring.SetTheory.Rank.ordinal_subset_level height x (high.symm ▸ hx))
  have cap (n : V) (hn : n ∈ (ω : V)) : znth cuts n ∈ H := high ▸ below _ (cutIn n hn)
  have two : (2 : V) ∈ (ω : V) := ofNat_mem_ω 2
  have bX : b ∈ X := (geometry 2 two).1.transitive C (geometry 2 two).2.1 _ hit
  have rd : ℒₛₑₜ-function₁[V] (fun n => cumulativeLevel (znth cuts n)) := by
    have := (cumulativeLevel_defines (V := V)).to_definable
    definability
  obtain ⟨rankCuts,_,_,rankAt⟩ := sequence_of_natural_function _ rd
  have ofStage (d : V) (hd : d ∈ (ω : V)) (_ : (2 : V) ∈ d) :=
    And.intro (geometry d hd).1 (geometry d hd).2.1
  obtain ⟨oldF,oldMaps,J,base⟩ := tower_graph_exists height δ rank power below cutSeq cutLen cutSup cutIn ofStage tower rankAt
  have ge (r : V) (t : SupportedTower W C H orbit levels locks cuts names r)
      (i : V) (hi : i ∈ (ω : V)) := geometry _ (t.2.2.2 i hi).1
  have readRow {r maps f j : V} (t : SupportedTower W C H orbit levels locks cuts names r)
      (e : TowerEvaluation W C D r maps j f rankCuts) (i : V) (hi : i ∈ (ω : V)) (x : V) (hx : x ∈ C) :
      value (znth maps i) x = value (towerFactor r i) x := by
    rw [e.readsMap i hi]
    have fact := (t.2.2.2 i hi).2.2.1
    exact (fixed_carrier_factor (ge r t i hi).1 (ge r t i hi).2.1 fact.2.1 fact.2.2.1
      (t.2.2.2 i hi).2.2.2.1.2.1).2.1 x hx
  have into (n : V) (hn : n ∈ (ω : V)) (x : V) (hx : x ∈ W) : value (znth oldMaps n) x ∈ W := by
    rw [readRow tower base n hn x (incC x hx)]
    exact (tower.2.2.2 n hn).2.2.2.1.2.2.2.2.1 x hx
  have slicesW (x : V) (_ : x ∈ ℘ D) (n : V) (hn : n ∈ (ω : V)) : x ∩ znth rankCuts n ∈ W :=
    inc _ (base.cutSubsets n hn _ (fun _ e => (mem_inter_iff.mp e).2))
  have sd : ℒₛₑₜ-function₁[V] (fun n => znth levels (znth degrees n)) := by definability
  obtain ⟨stages,_,_,stagesAt⟩ := sequence_of_natural_function _ sd
  have pairs (a : V) (ha : a ∈ W) (b' : V) (hb' : b' ∈ W) : (⟨a,b'⟩ₖ : V) ∈ W :=
    rank.symm ▸ pair_at_limit height closed (rank ▸ ha) (rank ▸ hb')
  obtain ⟨tests,test⟩ := tower_prescription_sequence (names := names) (stages := stages)
    dc base.system incC ωW pairs into slicesW finite entries (fun n hn => by
      dsimp only
      rw [stagesAt n hn,← power]
      obtain ⟨d,deep,_⟩ := lower n hn
      have t := geometry _ d
      exact ⟨t.1,t.2.1,t.1.transitive X (t.2.2.2.1 _ deep) _ (namesIn _ (ω_succ_closed hn)),fun live => full _ d deep live⟩)
  have hOrd : IsOrdinal H := high ▸ height.ordinal
  have sameHeight : height = hOrd.toOrdinal := Ordinal.ext high
  obtain ⟨refined,past,newTower,starts,back⟩ := refine_supported_tower (T := T)
    dc tower levelSeq levelLen cw ch Co ωC rfl bX hOrd (sameHeight ▸ closed) (high ▸ rank)
    power values cap geometry upper
    (fun d hd deep om => full d hd deep ⟨⟨ω,om⟩⟩) lower (fun n hn => by
      have t := test n hn
      exact ⟨(stagesAt n hn) ▸ t.1,t.2.1,t.2.2.2.1,t.2.2.2.2.1⟩)
  obtain ⟨newF,newMaps,K,new⟩ := tower_graph_exists height δ rank power below cutSeq cutLen cutSup cutIn ofStage newTower rankAt
  have oldDomain (n : V) (hn : n ∈ (ω : V)) : znth levels (towerDegree refined n) ⊆ znth levels (towerDegree rows n) := by
    rw [(back n hn).1,(lower n hn).2.2]
    have s := geometry _ (ω_succ_closed (lower n hn).1)
    exact s.1.transitive _ (s.2.2.2.1 _ (mem_succ_self _))
  have nodeDef : ℒₛₑₜ-predicate[V] (fun n => znth past n ∈ C) :=
    DefinableRel.comp (P := Membership.mem) (DefinableFunction.const C)
      (DefinableFunction₂.comp (F := znth) (DefinableFunction.const past) (DefinableFunction.projection 0))
  have nodes : ∀ n ∈ (ω : V), znth past n ∈ C := by
    apply naturalNumber_induction (fun n => znth past n ∈ C) nodeDef
    · rw [starts]; exact hit
    · intro n hn ih
      have tr := (ge refined newTower n hn).1
      have cIn := (ge refined newTower n hn).2.1
      have law := newTower.2.2.2 n hn
      have xIn := (ge refined newTower n hn).2.2.2.1 2 law.2.1
      have inS := tr.transitive _ xIn _ (back _ (ω_succ_closed hn)).2.1
      have fact := law.2.2.1
      apply (factor_comparisons fact.2.1 fact.2.2.1 _ inS C cIn).2.mpr
      rw [(back n hn).2.2.1,law.2.2.2.1.2.1]
      exact ih
  have cofinal := tower_limit_cofinal height δ high rank closed power ωW cutIn below newTower
    (fun d hd deep => by
      have r := geometry d hd
      exact ⟨r.1,r.2.1,r.1.transitive C r.2.1 H ch,r.1.transitive C r.2.1 _ ωC,fun om => full d hd deep ⟨⟨ω,om⟩⟩⟩)
    new.readsMap new.lower new.stable
  have tc (n : V) (hn : n ∈ (ω : V)) : IsTransitive (znth rankCuts n) := by
    rw [rankAt n hn]
    exact OpenTuring.SetTheory.Rank.level_transitive (δ.ordinal.of_mem (cutIn n hn)).toOrdinal
  obtain ⟨a,ha,atB⟩ := capture_backward_sequence trD inc incC new.system new.substep new.interstep new.lower new.stable
    (mem_power_iff.mp (power ▸ hit)) starts nodes
    (fun n hn => (readRow newTower new n hn _ (nodes _ (ω_succ_closed hn))).trans (back n hn).2.2.1)
    new.cutIn new.cutCover new.cutSubsets new.cutFixed tc (fun z hz => by
      obtain ⟨n,hn,spot,_⟩ := cofinal z ((mem_power_iff.mp (power ▸ hit)) z hz)
      exact ⟨n,hn,(rankAt n hn).symm ▸ spot⟩)
  refine ⟨rankCuts,oldF,oldMaps,J,refined,newF,newMaps,K,rankAt,base,newTower,new,?_,a,ha,(new.valueOf a ha).trans atB⟩
  intro x y xy
  have hx := (mem_prod_iff.mp (entries _ xy))
  have xA : x ∈ ℘ D := by
    obtain ⟨u,hu,v,_,eq⟩ := hx
    exact (kpair_inj eq).1.symm ▸ hu
  have ld : ℒₛₑₜ-function₁[V] (fun n => x ∩ znth rankCuts n) :=
    DefinableFunction₂.comp (F := inter) (DefinableFunction.const x)
      (DefinableFunction₂.comp (F := znth) (DefinableFunction.const rankCuts) (DefinableFunction.projection 0))
  obtain ⟨slices,_,_,slice⟩ := sequence_of_natural_function _ ld
  have agrees (n : V) (hn : n ∈ (ω : V)) (m : V) (hm : m ∈ (ω : V)) :
      value (znth newMaps n) (prescribedArgument C oldMaps slices n m) =
      value (znth oldMaps n) (prescribedArgument C oldMaps slices n m) := by
    have t := test n hn
    obtain ⟨i,slot,s,readS,col,len,readCol⟩ := t.2.2.2.2.2.2 _ _ xy
    let dt := znth levels (towerDegree refined n)
    let st := znth levels (towerDegree rows n)
    have newFacts := newTower.2.2.2 n hn
    have oldFacts := tower.2.2.2 n hn
    have dtTr := (ge refined newTower n hn).1
    have stTr := (ge rows tower n hn).1
    have om := dtTr.transitive C (ge refined newTower n hn).2.1 _ ωC
    have omS := oldDomain n hn _ om
    have dZF := full _ newFacts.1 newFacts.2.1 ⟨⟨ω,om⟩⟩
    have sZF := full _ oldFacts.1 oldFacts.2.1 ⟨⟨ω,omS⟩⟩
    have testIn : znth tests n ∈ dt := by
      change znth tests n ∈ znth levels (towerDegree refined n)
      rw [(back n hn).1,← stagesAt n hn]
      exact t.1
    have ⟨inW,edgeEq⟩ := frozen_prescription_agreement dtTr stTr trW (oldDomain n hn) om dZF sZF
      newFacts.2.2.1.2.1 newFacts.2.2.1.2.2.1 oldFacts.2.2.1.2.1 oldFacts.2.2.1.2.2.1
      t.2.1 testIn t.2.2.1 t.2.2.2.2.2.1 slot hm col len ((back n hn).2.2.2 0 zero_mem_ω t.2.2.1)
    have e : prescribedArgument C oldMaps slices n m = prescribedArgument C oldMaps s n m := by
      unfold prescribedArgument
      let j := add (SetTheory.succ n) m
      have h := add_mem_omega _ _ (ω_succ_closed hn) hm
      rw [slice j h,readS j h]
    rw [e,← readCol m hm]
    exact (readRow newTower new n hn _ (incC _ inW)).trans (edgeEq.trans (readRow tower base n hn _ (incC _ inW)).symm)
  rw [new.valueOf x xA,base.valueOf x xA]
  exact limit_root_agreement inc incC base.system new.system base.substep new.substep base.lower new.lower base.stable new.stable
    base.cutIn base.cutCover base.cutSubsets base.cutFixed new.cutFixed slice agrees

set_option maxHeartbeats 1000000 in
/-- The separated tower family interpolates every ground finite
condition. Its unchanged prefix supplies the chart before any witness
request, and its refined tail supplies the requested preimage. -/
theorem supported_family_interpolation {T W C H orbit levels locks cuts names q family : V}
    (height δ : Ordinal V) (high : height.val = H) (below : δ ≤ height) (closed : OpenTuring.SetTheory.Rank.SuccClosed height)
    (rank : W = cumulativeLevel height.val) (power : C = ℘ W) (ωW : (ω : V) ⊆ W) (ωC : (ω : V) ∈ C)
    (dc : OpenTuring.SetTheory.Choice.PointedDC V)
    (levelSeq : Seq levels) (levelLen : lh levels = (ω : V))
    (cutSeq : Seq cuts) (cutLen : lh cuts = (ω : V)) (cutSup : δ.val = ⋃ˢ range cuts)
    (cutIn : ∀ n ∈ (ω : V), znth cuts n ∈ δ.val)
    (Co : orbit ∈ C) (values : ∀ i ∈ (ω : V), znth orbit i ∈ H)
    (geometry : ∀ d ∈ (ω : V), IsTransitive (znth levels d) ∧ C ∈ znth levels d ∧
      znth locks d = range (levels ↾ d) ∧ (∀ j ∈ d, znth levels j ∈ znth levels d) ∧
      ∃ q ∈ znth levels (SetTheory.succ d), q ∈ (znth levels d) ^ C ∧ range q = znth levels d)
    (upper : ∀ d ∈ (ω : V), znth levels d ⊆ T)
    (full : ∀ d ∈ (ω : V), ∀ j ∈ (ω : V), d = SetTheory.succ j →
      ∀ live : Nonempty (Domain (fun x y : V => x ∈ y) (znth levels d)),
        letI := live
        (Domain (fun x y : V => x ∈ y) (znth levels d))↓[ℒₛₑₜ] ⊧* 𝗭𝗙)
    (starts : znth names 0 = q) (namesIn : ∀ n ∈ (ω : V), znth names n ∈ znth levels 2)
    (chartFn : q ∈ (znth levels 1) ^ C) (onto : range q = znth levels 1)
    (familyRead : ∀ f, f ∈ family ↔ f ∈ C ^ (℘ (cumulativeLevel δ.val)) ∧
      SupportedTowerGraph W C H orbit levels locks cuts names (cumulativeLevel δ.val) f)
    (trD : IsTransitive (znth levels 1)) (cD : C ∈ znth levels 1) :
    PrefixInterpolation (℘ (cumulativeLevel δ.val)) C (znth levels 1) family q trD cD := by
  let D := cumulativeLevel δ.val
  let A := ℘ D
  have trW : IsTransitive W := rank.symm ▸ OpenTuring.SetTheory.Rank.level_transitive height
  have inc : D ⊆ W := rank.symm ▸ cumulativeLevel_mono below
  have smallZF (d : V) (hd : d ∈ (ω : V)) (deep : (2 : V) ∈ d)
      (live : Nonempty (Domain (fun x y : V => x ∈ y) (znth levels d))) :
      letI := live
      (Domain (fun x y : V => x ∈ y) (znth levels d))↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := by
    rcases natural_zero_or_succ d hd with zero | ⟨j,hj,eq⟩
    · rw [zero,zero_def] at deep
      exact (not_mem_empty deep).elim
    · exact full d hd j hj eq live
  have model (d : V) (hd : d ∈ (ω : V)) (deep : (2 : V) ∈ d) :=
    let info := geometry d hd
    And.intro info.1 info.2.1
  have cofinal {r m j f rCuts : V} (tow : SupportedTower W C H orbit levels locks cuts names r)
      (eval : TowerEvaluation W C D r m j f rCuts) (atCut : ∀ k ∈ (ω : V), znth rCuts k = cumulativeLevel (znth cuts k)) :
      ∀ y ∈ W, ∃ d ∈ D, y ∈ value j d := by
    have hC : H ∈ C := power.symm ▸ mem_power_iff.mpr
      (fun u hu => rank.symm ▸ OpenTuring.SetTheory.Rank.ordinal_subset_level height u (high.symm ▸ hu))
    have reaches := tower_limit_cofinal height δ high rank closed power ωW cutIn below tow
      (fun t ht deep => by
        have g := geometry t ht
        exact ⟨g.1,g.2.1,g.1.transitive C g.2.1 H hC,g.1.transitive C g.2.1 _ ωC,
          fun om => smallZF t ht deep ⟨⟨ω,om⟩⟩⟩) eval.readsMap eval.lower eval.stable
    intro y hy
    obtain ⟨n,hn,hit,_⟩ := reaches y hy
    exact ⟨_,eval.cutIn n hn,(atCut n hn).symm ▸ hit⟩
  have rankDef (h : V) : ℒₛₑₜ-function₁[V] (fun n => cumulativeLevel (znth h n)) := by
    have := (cumulativeLevel_defines (V := V)).to_definable
    definability
  obtain ⟨rankCuts,_,_,ranks⟩ := sequence_of_natural_function _ (rankDef cuts)
  intro p hp
  obtain ⟨entries,finite,f,hf,part⟩ := mem_freezingPoset.mp hp
  obtain ⟨fFn,rows,ms,J,tower,mapAt,jFn,jReads,fReads⟩ := (familyRead f).mp hf
  obtain ⟨old,oldMaps,oldJ,orig⟩ := tower_graph_exists height δ rank power below cutSeq cutLen cutSup cutIn model tower ranks
  have oldValues := tower_values_unique orig mapAt jFn jReads fReads
  obtain ⟨n,hn,tail,degrees,tailTower,tailAt,degreesAt⟩ := supported_tower_tail tower
  have one : (1 : V) ∈ (ω : V) := ofNat_mem_ω 1
  have two : (2 : V) ∈ (ω : V) := ofNat_mem_ω 2
  have cX := (geometry 2 two).2.1
  obtain ⟨initial,head,prior,elem,fixed,onto',headRead,act,nat⟩ :=
    tower_prefix_chart tower levelSeq levelLen (fun i hi =>
      ⟨(geometry i hi).1,(geometry i hi).2.1,(geometry i hi).2.2.1,(geometry i hi).2.2.2.1⟩)
      orig.system orig.readsMap starts namesIn chartFn onto hn cD trD cX
      (full 2 two 1 one rfl ⟨⟨C,cX⟩⟩)
  have tIn (i : V) (hi : i ∈ (ω : V)) : znth (finiteTail cuts n) i ∈ δ.val := by
    rw [finiteTail_at _ _ hi]
    exact cutIn _ (add_mem_omega n i hn hi)
  have grow (i : V) (hi : i ∈ (ω : V)) : znth cuts i ∈ znth cuts (SetTheory.succ i) :=
    (tower.2.2.2 i hi).2.2.2.2.2.1 _ (tower.2.2.2 i hi).2.2.2.2.1
  obtain ⟨tailSeq,tailLen⟩ := finite_tail_shape cuts n
  have tailSup := finite_tail_cofinal hn cutSeq cutLen cutIn grow cutSup
  obtain ⟨tailCuts,_,_,tailRanks⟩ := sequence_of_natural_function _ (rankDef (finiteTail cuts n))
  obtain ⟨r,rm,rJ,rest⟩ := tower_graph_exists height δ rank power below tailSeq tailLen tailSup tIn model tailTower tailRanks
  have suffix {m m' j j' k k' l l' oldRows tailRows : V}
      (outer : TowerEvaluation W C D oldRows m j k l) (inner : TowerEvaluation W C D tailRows m' j' k' l')
      (matchRows : ∀ i ∈ (ω : V), znth oldRows (add n i) = znth tailRows i) :
      ∀ i ∈ (ω : V), znth m (add n i) = znth m' i := by
    intro i hi
    rw [outer.readsMap _ (add_mem_omega n i hn hi),inner.readsMap i hi]
    unfold towerFactor
    rw [matchRows i hi]
  have split := evaluated_tower_split trW inc power hn orig rest (suffix orig rest (fun i hi => (tailAt i hi).symm))
    (cofinal tower orig ranks)
  have covering (x y : V) (xy : (⟨x,y⟩ₖ : V) ∈ p) : ∃ u, (head u).val = y := by
    have entry := part _ xy
    obtain ⟨xA,yC⟩ := mem_of_mem_functions fFn entry
    let := IsFunction.of_mem fFn
    let u : Domain (fun a b : V => a ∈ b) C := ⟨value r x,(mem_of_mem_functions rest.map (function_value_entry rest.map xA)).2⟩
    exact ⟨u,(headRead u).trans ((split x xA).symm.trans ((oldValues x xA).symm.trans (value_of_entry entry)))⟩
  refine ⟨initial,elem,fixed,head,prior,onto',act,nat,covering,?_⟩
  intro b
  obtain ⟨more,oldTail,om,oj,replacement,newTail,nm,nj,rankReads,oldEval,replaced,newEval,keeps,x,hx,hit⟩ :=
    capture_tower_condition height δ high below closed rank power ωW ωC dc tailTower levelSeq levelLen
      tailSeq tailLen tailSup tIn Co values geometry upper smallZF degreesAt
      (fun i hi => by rw [finiteTail_at _ _ hi]; exact namesIn _ (add_mem_omega n i hn hi)) b.property finite entries
  obtain ⟨joined,jt,samePrefix,sameTail⟩ := splice_supported_tower hn tower replaced
  obtain ⟨k,km,kj,computed⟩ := tower_graph_exists height δ rank power below cutSeq cutLen cutSup cutIn model jt ranks
  have fn : k ∈ family := (familyRead k).mpr ⟨computed.map,joined,km,kj,jt,computed.readsMap,computed.lower,computed.stable,computed.valueOf⟩
  have same : inversePrefix C km n = inversePrefix C oldMaps n := by
    apply prefix_eq_of_agreement C _ _ n hn
    intro i hi
    have time := (IsOrdinal.ω (V := V)).toIsTransitive.transitive n hn i hi
    rw [computed.readsMap i time,orig.readsMap i time]
    unfold towerFactor
    rw [samePrefix i hi]
  have splitNew := evaluated_tower_split trW inc power hn computed newEval (suffix computed newEval sameTail)
    (cofinal jt computed ranks)
  have tailValues := tower_values_unique rest oldEval.readsMap oldEval.lower oldEval.stable oldEval.valueOf
  refine ⟨k,fn,?_,x,hx,?_⟩
  · intro e he
    obtain ⟨y,_,z,_,eq⟩ := mem_prod_iff.mp (entries _ he)
    subst e
    have h := (mem_of_mem_functions fFn (part _ he)).1
    let := IsFunction.of_mem fFn
    have eq : value k y = z := by
      rw [splitNew y h,same,keeps y z he,tailValues y h,← split y h,← oldValues y h]
      exact value_of_entry (part _ he)
    exact eq ▸ function_value_entry computed.map h
  · rw [splitNew x hx,same,hit]
    exact (headRead b).symm

section
variable [Countable V] {T W C H orbit levels locks cuts names q seed γ : V}
    (height δ : Ordinal V) (high : height.val = H) (below : δ ≤ height)
    (closed : OpenTuring.SetTheory.Rank.SuccClosed height) (lowerClosed : OpenTuring.SetTheory.Rank.SuccClosed δ)
    (rank : W = cumulativeLevel height.val) (power : C = ℘ W) (ωW : (ω : V) ⊆ W) (ωC : (ω : V) ∈ C)
    (dc : OpenTuring.SetTheory.Choice.PointedDC V)
    (levelSeq : Seq levels) (levelLen : lh levels = (ω : V))
    (cutSeq : Seq cuts) (cutLen : lh cuts = (ω : V)) (cutSup : δ.val = ⋃ˢ range cuts)
    (cutIn : ∀ n ∈ (ω : V), znth cuts n ∈ δ.val)
    (Co : orbit ∈ C) (values : ∀ i ∈ (ω : V), znth orbit i ∈ H)
    (geometry : ∀ d ∈ (ω : V), IsTransitive (znth levels d) ∧ C ∈ znth levels d ∧
      znth locks d = range (levels ↾ d) ∧ (∀ j ∈ d, znth levels j ∈ znth levels d) ∧
      ∃ q ∈ znth levels (SetTheory.succ d), q ∈ (znth levels d) ^ C ∧ range q = znth levels d)
    (upper : ∀ d ∈ (ω : V), znth levels d ⊆ T)
    (full : ∀ d ∈ (ω : V), ∀ j ∈ (ω : V), d = SetTheory.succ j →
      ∀ live : Nonempty (Domain (fun x y : V => x ∈ y) (znth levels d)),
        letI := live
        (Domain (fun x y : V => x ∈ y) (znth levels d))↓[ℒₛₑₜ] ⊧* 𝗭𝗙)
    (starts : znth names 0 = q) (namesIn : ∀ n ∈ (ω : V), znth names n ∈ znth levels 2)
    (chartFn : q ∈ (znth levels 1) ^ C) (onto : range q = znth levels 1)
    (tower : SupportedTower W C H orbit levels locks cuts names seed)
    (ωD : (ω : V) ∈ cumulativeLevel δ.val)
include high below closed lowerClosed rank power ωW ωC dc levelSeq levelLen cutSeq cutLen cutSup
  cutIn Co values geometry upper full starts namesIn chartFn onto tower ωD

omit [Countable V] in
set_option maxHeartbeats 800000 in
/-- Evaluate the tower at a parameter in the first rank cut. The resulting
nonempty family has the interpolation and preservation laws for either
reflection argument, independently of the sentence being reflected. -/
theorem supported_reflection_family
    (γCut : γ ∈ cumulativeLevel (znth cuts 0))
    (trS : IsTransitive (znth levels 1)) (cS : C ∈ znth levels 1) :
    let A := ℘ (cumulativeLevel δ.val)
    IsTransitive A ∧ IsTransitive C ∧ (ω : V) ∈ A ∧ γ ∈ A ∧
    ∃ family : V, IsNonempty family ∧ (∀ k ∈ family, k ∈ C ^ A) ∧
      (∀ k ∈ family, value k γ = γ) ∧
      (∀ k ∈ family, ∀ x ∈ A, ∀ y ∈ A, x ∈ y ↔ value k x ∈ value k y) ∧
      PrefixInterpolation A C (znth levels 1) family q trS cS := by
  let D := cumulativeLevel δ.val
  let A := ℘ D
  have trD := OpenTuring.SetTheory.Rank.level_transitive δ
  have trW : IsTransitive W := rank.symm ▸ OpenTuring.SetTheory.Rank.level_transitive height
  have inc : D ⊆ W := rank.symm ▸ cumulativeLevel_mono below
  have trA : IsTransitive A :=
    ⟨fun a ha b hb => mem_power_iff.mpr (trD.transitive b ((mem_power_iff.mp ha) b hb))⟩
  have trC : IsTransitive C := power.symm ▸
    (show IsTransitive (℘ W) from ⟨fun a ha b hb => mem_power_iff.mpr (trW.transitive b ((mem_power_iff.mp ha) b hb))⟩)
  have γD : γ ∈ D := cumulativeLevel_mono
    (show (δ.ordinal.of_mem (cutIn 0 zero_mem_ω)).toOrdinal ≤ δ from le_of_lt (cutIn 0 zero_mem_ω)) _ γCut
  have γA : γ ∈ A := mem_power_iff.mpr (trD.transitive γ γD)
  obtain ⟨family,familyRead⟩ := supported_tower_family W C H orbit levels locks cuts names D
  have rankDef : ℒₛₑₜ-function₁[V] (fun n => cumulativeLevel (znth cuts n)) := by
    have := (cumulativeLevel_defines (V := V)).to_definable
    definability
  obtain ⟨rankCuts,_,_,rankAt⟩ := sequence_of_natural_function _ rankDef
  have gSmall : γ ⊆ znth rankCuts 0 := by
    rw [rankAt 0 zero_mem_ω]
    let alpha := (δ.ordinal.of_mem (cutIn 0 zero_mem_ω)).toOrdinal
    exact (OpenTuring.SetTheory.Rank.level_transitive alpha).transitive γ γCut
  have levelsStage (i : V) (hi : i ∈ (ω : V)) (_ : (2 : V) ∈ i) :=
    And.intro (geometry i hi).1 (geometry i hi).2.1
  obtain ⟨f,m,J,e⟩ := tower_graph_exists height δ rank power below cutSeq cutLen cutSup cutIn levelsStage tower rankAt
  have live : IsNonempty family := ⟨f,(familyRead _).mpr ⟨e.map,seed,m,J,tower,e.readsMap,e.lower,e.stable,e.valueOf⟩⟩
  have facts (k : V) (hk : k ∈ family) :
      value k γ = γ ∧ ∀ x ∈ A, ∀ y ∈ A, x ∈ y ↔ value k x ∈ value k y := by
    obtain ⟨kFn,r,ms,j,rTower,readsMs,jFn,jRead,kRead⟩ := (familyRead k).mp hk
    obtain ⟨g,gs,J,eval⟩ := tower_graph_exists height δ rank power below cutSeq cutLen cutSup cutIn levelsStage rTower rankAt
    have hC : H ∈ C := power.symm ▸ mem_power_iff.mpr
      (fun u hu => rank.symm ▸ OpenTuring.SetTheory.Rank.ordinal_subset_level height u (high.symm ▸ hu))
    have cofinal := tower_limit_cofinal height δ high rank closed power ωW cutIn below rTower
      (fun i hi deep => by
        have r := geometry i hi
        refine ⟨r.1,r.2.1,r.1.transitive C r.2.1 H hC,r.1.transitive C r.2.1 _ ωC,fun om => ?_⟩
        rcases natural_zero_or_succ i hi with zero | ⟨t,ht,eq⟩
        · rw [zero,zero_def] at deep
          exact (not_mem_empty deep).elim
        · exact full i hi t ht eq ⟨⟨ω,om⟩⟩) eval.readsMap eval.lower eval.stable
    have covered (x : V) (hx : x ∈ W) : ∃ d ∈ D, x ⊆ value J d := by
      obtain ⟨n,hn,_,small⟩ := cofinal x hx
      exact ⟨_,eval.cutIn n hn,(rankAt n hn).symm ▸ small⟩
    have law := evaluated_tower_preserves δ lowerClosed trW power inc eval covered γD gSmall
    have eq := tower_values_unique eval readsMs jFn jRead kRead
    refine ⟨(eq γ γA).trans law.1,fun x hx y hy => ?_⟩
    rw [eq x hx,eq y hy]
    exact law.2 x hx y hy
  have dense := supported_family_interpolation height δ high below closed rank power ωW ωC dc levelSeq levelLen cutSeq cutLen
    cutSup cutIn Co values geometry upper full starts namesIn chartFn onto familyRead trS cS
  exact ⟨trA,trC,mem_power_iff.mpr (trD.transitive _ ωD),γA,family,live,
    fun k hk => ((familyRead k).mp hk).1,fun k hk => (facts k hk).1,
    fun k hk => (facts k hk).2,dense⟩

set_option maxHeartbeats 800000 in
/-- Reflect the fixed bad-rule sentence from the first reserve. The
forcing uses the actual supported family constructed from the seed. -/
theorem reflected_stage_from_supported_tower
    (γCut : γ ∈ znth cuts 0)
    (cS : C ∈ znth levels 1) (γS : γ ∈ znth levels 1)
    (bad : (lower locatedBadDef id Empty.elim).eval (OpenTuring.SetTheory.Coding.SetElementarity.domainMem (znth levels 1))
      (![⟨C,cS⟩,⟨γ,γS⟩] : Fin 2 → Domain (fun a b : V => a ∈ b) (znth levels 1))) :
    ∃ ξ : Ordinal V, StageHasBadRule (cumulativeLevel δ.val) (℘ (cumulativeLevel δ.val)) γ
      (relativeConstructibleStage (℘ (cumulativeLevel δ.val)) ξ.val) := by
  let S := znth levels (1 : V)
  have one : (1 : V) ∈ (ω : V) := ofNat_mem_ω 1
  have trS : IsTransitive S := (geometry 1 one).1
  let : Nonempty (Domain (fun a b : V => a ∈ b) S) := ⟨⟨C,cS⟩⟩
  let : (Domain (fun a b : V => a ∈ b) S)↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := full 1 one 0 zero_mem_ω rfl inferInstance
  have γRank : γ ∈ cumulativeLevel (znth cuts 0) :=
    OpenTuring.SetTheory.Rank.ordinal_subset_level (δ.ordinal.of_mem (cutIn 0 zero_mem_ω)).toOrdinal γ γCut
  obtain ⟨trA,trC,ωA,γA,family,live,functions,fixed,mem,dense⟩ :=
    supported_reflection_family height δ high below closed lowerClosed rank power ωW ωC dc
      levelSeq levelLen cutSeq cutLen cutSup cutIn Co values geometry upper full starts namesIn
      chartFn onto tower ωD γRank trS cS
  have smaller := reflected_stage_from_family trA trC trS cS ωA γA γS chartFn live functions fixed mem dense bad
  simpa only [RelativeSetOperations.union_power] using smaller

end

set_option maxHeartbeats 800000 in
/-- A reserve record with the original peak action reflects its named
bad index below the critical point. -/
theorem reflected_stage_from_reserve_record [Countable V] {C a θ seed h p g W H orbit κ β γ : V}
    (record : ReserveRecord C a θ seed h p g) (θOrd : IsOrdinal θ) (trC : IsTransitive C)
    (height : Ordinal V) (high : height.val = H) (closed : OpenTuring.SetTheory.Rank.SuccClosed height)
    (rank : W = cumulativeLevel height.val) (power : C = ℘ W)
    (ωW : (ω : V) ⊆ W) (ωC : (ω : V) ∈ C)
    (dc : OpenTuring.SetTheory.Choice.PointedDC V)
    (full : ∀ d, (d = p ∨ ∃ n ∈ (ω : V), d = znth h (SetTheory.succ n)) →
      ∀ live : Nonempty (Domain (fun x y : V => x ∈ y) (relativeConstructibleStage C d)),
        letI := live
        (Domain (fun x y : V => x ∈ y) (relativeConstructibleStage C d))↓[ℒₛₑₜ] ⊧* 𝗭𝗙)
    (peak : CriticalFactor (relativeConstructibleStage C p) κ g)
    (act : FactorAction (value g) W C H orbit ∅ κ)
    (κH : κ ∈ H) (values : ∀ i ∈ (ω : V), znth orbit i ∈ H) (Co : orbit ∈ C)
    (βκ : β ∈ κ) (γβ : γ ∈ β) (ωβ : (ω : V) ∈ β) (bad : BadIndex C γ a) :
    ∃ δ : Ordinal V, γ ∈ δ.val ∧ δ.val ∈ H ∧ OpenTuring.SetTheory.Rank.SuccClosed δ ∧
      ∃ ξ : Ordinal V, StageHasBadRule (cumulativeLevel δ.val) (℘ (cumulativeLevel δ.val)) γ
        (relativeConstructibleStage (℘ (cumulativeLevel δ.val)) ξ.val) := by
  let Pk := relativeConstructibleStage C p
  have pC : C ∈ Pk := record.2.2.2.2.1
  have trP := stages_transitive C (θOrd.of_mem record.2.2.2.1).toOrdinal
  have ωP := trP.transitive C pC _ ωC
  have oP := trP.transitive C pC _ Co
  have fullP := full p (.inl rfl) ⟨⟨ω,ωP⟩⟩
  have hOrd : IsOrdinal H := high ▸ height.ordinal
  have heq : height = hOrd.toOrdinal := Ordinal.ext high
  obtain ⟨levels,locks,roots,names,q,qFn,onto,start,sq,len,geometry,rows⟩ := seed_from_reserve_record
    record θOrd trC dc ωP fullP peak act hOrd (heq ▸ closed) (high ▸ rank) power κH values oP βκ
  obtain ⟨δ,βδ,δκ,lowerClosed,cuts,init,cutSq,cutLen,cutSup,cutZero,cutIn,tower⟩ :=
    support_seed_tower peak.1 βκ (fun n hn => (rows n hn).1) (fun n hn => (rows n hn).2)
  have κHeight : κ ∈ height.val := high.symm ▸ κH
  have δH : δ < height := lt_of_le_of_lt δκ (show peak.1.toOrdinal < height from κHeight)
  have γδ : γ ∈ δ.val := δ.ordinal.toIsTransitive.transitive _ βδ _ γβ
  have ωD : (ω : V) ∈ cumulativeLevel δ.val := OpenTuring.SetTheory.Rank.ordinal_subset_level δ _
    (δ.ordinal.toIsTransitive.transitive _ βδ _ ωβ)
  have one : (1 : V) ∈ (ω : V) := ofNat_mem_ω 1
  let S := znth levels (1 : V)
  have g1 := geometry 1 one
  have chart := (record.2.2.2.2.2.2.2.2.2 0 zero_mem_ω).2.1
  rw [record.2.2.1] at chart
  have sEq : S = relativeConstructibleStage C (znth h 1) := g1.1
  have earlier : relativeConstructibleStage C a ∈ S := by
    rw [sEq]
    exact chart.2.2.2.2.1
  have aIn : a ∈ S := by
    rw [sEq]
    exact chart.2.2.2.1
  have gamma : γ ∈ S := g1.2.1.transitive _ earlier _ bad.2.2.2.1
  have omega : (ω : V) ∈ S := g1.2.1.transitive C g1.2.2.1 _ ωC
  let : Nonempty (Domain (fun a b : V => a ∈ b) S) := ⟨⟨C,g1.2.2.1⟩⟩
  let : (Domain (fun a b : V => a ∈ b) S)↓[ℒₛₑₜ] ⊧* 𝗭𝗙 :=
    stage_zf_of_eq sEq (full _ (.inr ⟨0,zero_mem_ω,rfl⟩)) inferInstance
  let c : Domain (fun a b : V => a ∈ b) S := ⟨C,g1.2.2.1⟩
  let τ : Domain (fun a b : V => a ∈ b) S := ⟨γ,gamma⟩
  have holds := located_bad_in_reserve g1.2.1 omega c τ trC bad.1.toOrdinal aIn earlier
    bad.2.1 bad.2.2.1 bad.2.2.2.1 bad.2.2.2.2
  have lowerH := reflected_stage_from_supported_tower (T := Pk) height δ high δH.le closed lowerClosed rank power ωW ωC dc
    sq len cutSq cutLen cutSup cutIn Co values
    (fun i hi => by
      have facts := geometry i hi
      exact ⟨facts.2.1,facts.2.2.1,facts.2.2.2.2⟩)
    (fun i hi => (geometry i hi).2.2.2.1)
    (fun d hd j hj eq live => by
      exact stage_zf_of_eq (geometry d hd).1 (full _ (.inr ⟨j,hj,congrArg (znth h) eq⟩)) live)
    start (fun n hn => (rows n hn).2.2.1) qFn onto tower ωD (cutZero.symm ▸ γβ)
    g1.2.2.1 gamma ((quoted locatedBadDef ![c,τ]).mpr holds)
  exact ⟨δ,γδ,high ▸ (show δ.val ∈ height.val from δH),lowerClosed,lowerH⟩

end OpenTuring.Theory.I0.Iteration.InverseReflection
