module
public import OpenTuring.SetTheory.Recursion.FoundationSequences
public import OpenTuring.Theory.I0.Iteration.Choice.ChoiceForcingRankGroundCritical
public import OpenTuring.Theory.I0.Iteration.InverseReflection.Choice
public import OpenTuring.Theory.I0.Iteration.InverseReflection.ForcedRule
public import OpenTuring.Theory.I0.Iteration.InverseReflection.ForcedTower
public import OpenTuring.Theory.I0.Iteration.InverseReflection.Theta
public import OpenTuring.Theory.I0.Iteration.Limit.LimitOrbitTransfer

public section


open OpenTuring.SetTheory.Recursion (seq_function_into)

open OpenTuring.SetTheory.Classes (RelativeConstructible base_in_class class_mem relativeConstructibleStage stages_subset stages_transitive)

open OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory OpenTuring.SetTheory.Choice
open OpenTuring.SetTheory.Classes (TransitiveClass)
open OpenTuring.SetTheory.Graphs

open OpenTuring.SetTheory.Classes (ConstructiblePoint basePoint class_zf)

namespace OpenTuring.Theory.I0.Iteration.InverseReflection
open OpenTuring.SetTheory (MembershipEndEmbedding)
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.FirstOrder.MembershipFragment (Formula)
open OpenTuring.SetTheory.Coding.AssignmentCode (Domain)

open OpenTuring.SetTheory.Rank (cumulativeLevel cumulativeLevelDef cumulativeLevel_defines cumulativeLevel_mono)
open OpenTuring.SetTheory.Forcing OpenTuring.SetTheory.Forcing.RankForcing OpenTuring.FirstOrder.MembershipFragment OpenTuring.SetTheory.RelativeHierarchy OpenTuring.Theory.I0.Iteration OpenTuring.SetTheory.Graphs

attribute [local instance] stageSetStructure
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

def forcedStageTest : Formula 2 := lower forcedRuleDef id Empty.elim

/-- The witnesses to the bounded forcing matrix remain valid in every
later stage containing them. -/
theorem forced_stage_upward {C x : V} {α β : Ordinal V} (le : α ≤ β)
    (yes : StageTest forcedStageTest C x α.val) : StageTest forcedStageTest C x β.val := by
  obtain ⟨c,a,hc,ha,holds⟩ := yes
  let inc := stages_subset C le
  let C' : Domain (fun x y : V => x ∈ y) (relativeConstructibleStage C β.val) := ⟨c.val,inc _ c.property⟩
  let x' : Domain (fun x y : V => x ∈ y) (relativeConstructibleStage C β.val) := ⟨a.val,inc _ a.property⟩
  have old := (quoted forcedRuleDef ![c,a]).mp holds
  have next := forcedRule_upward (stages_transitive C α) (stages_transitive C β) inc c a old
  exact ⟨C',x',hc,ha,(quoted forcedRuleDef ![C',x']).mpr next⟩

private def FirstTest (φ : Formula 2) (C x a : V) : Prop :=
  IsOrdinal a ∧ StageTest φ C x a ∧ ∀ b ∈ a, ¬StageTest φ C x b

private def firstTestDef (φ : Formula 2) : SetTheorySemisentence 3 :=
  let test := stageTestDef φ
  “C x a. !IsOrdinal.dfn a ∧ !test C x a ∧ ∀ b ∈ a, ¬!test C x b”

private theorem firstTest_defines (φ : Formula 2) : ℒₛₑₜ-relation₃[V] (FirstTest φ) via firstTestDef φ := by
  exact .mk fun v => by
    simp [FirstTest,firstTestDef,IsOrdinal.defined.iff,(stageTest_defines φ).iff,Matrix.comp_vecCons',Function.comp_def,
      Matrix.vec_single_eq_const]

private theorem firstTest_unique {φ : Formula 2} {C x a b : V} (one : FirstTest φ C x a) (two : FirstTest φ C x b) : a = b := by
  rcases lt_trichotomy one.1.toOrdinal two.1.toOrdinal with l | eq | r
  · exact (two.2.2 _ l one.2.1).elim
  · exact congrArg Ordinal.val eq
  · exact (one.2.2 _ r two.2.1).elim

private theorem firstForcedStage {C x θ : V}
    (φ : Formula 2) (θOrd : IsOrdinal θ) (holds : ∃ a : Ordinal V, a.val ∈ θ ∧ StageTest φ C x a.val) :
    ∃ a ∈ θ, FirstTest φ C x a := by
  have defTest : ℒₛₑₜ-predicate[V] (StageTest φ C x) := by
    letI := (stageTest_defines (V := V) φ).to_definable
    exact DefinableRel₃.comp (P := StageTest φ) (DefinableFunction.const C)
      (DefinableFunction.const x) (DefinableFunction.projection 0)
  obtain ⟨a,ha,yes⟩ := holds
  obtain ⟨b,ok,least⟩ := exists_minimal _ defTest ⟨a,yes⟩
  have inθ := lt_of_le_of_lt (least a yes) (show a < θOrd.toOrdinal from ha)
  exact ⟨b.val,inθ,b.ordinal,ok,fun d hd bad => (not_lt_of_ge (least (b.ordinal.of_mem hd).toOrdinal bad)) hd⟩

private def forcedLowerDef : SetTheorySemisentence 3 :=
  let test := stageTestDef forcedStageTest
  “H β x. ∃ δ ∈ H, !IsOrdinal.dfn δ ∧ β ∈ δ ∧ (∀ a ∈ δ, ∃ b ∈ δ, !succ.dfn b a) ∧
    ∃ W A i, !cumulativeLevelDef W δ ∧ !power.dfn A W ∧ !IsOrdinal.dfn i ∧ !test A x i”

private theorem forcedLower_eval (H β x : V) :
    forcedLowerDef.Evalb ![H,β,x] ↔ ∃ δ : Ordinal V, δ.val ∈ H ∧ β ∈ δ.val ∧ OpenTuring.SetTheory.Rank.SuccClosed δ ∧
      ∃ i : Ordinal V, StageTest forcedStageTest (℘ (cumulativeLevel δ.val)) x i.val := by
  simp [forcedLowerDef,IsOrdinal.defined.iff,succ.defined.iff,cumulativeLevel_defines.iff,power.defined.iff,
    (stageTest_defines forcedStageTest).iff,Matrix.comp_vecCons',Function.comp_def,Matrix.vec_single_eq_const,-Subtype.exists]
  constructor
  · rintro ⟨δ,hδ,ord,bδ,cl,i,io,yes⟩
    exact ⟨ord.toOrdinal,hδ,bδ,fun a ha => cl a.val ha,io.toOrdinal,yes⟩
  · rintro ⟨δ,hδ,bδ,cl,i,yes⟩
    exact ⟨δ.val,hδ,δ.ordinal,bδ,fun a ha => cl (δ.ordinal.of_mem ha).toOrdinal ha,i.val,i.ordinal,yes⟩

set_option maxHeartbeats 1800000 in
/-- A bounded bad-rule forcing test reflects to the carrier of a rank
strictly between the packed parameter's bound and the original height. -/
theorem _root_.OpenTuring.Theory.I0.Iteration.Witness.forced_rule_reflects [Countable V]
    {height κ W X U seed : V} (w : Witness height κ W X U seed)
    (closed : OpenTuring.SetTheory.Rank.SuccClosed w.heightOrdinal.toOrdinal) :
    letI := class_zf X
    let P := ConstructiblePoint X
    let C := basePoint X
    let H : P := ⟨height,OpenTuring.SetTheory.Classes.ordinal_in_class X w.heightOrdinal.toOrdinal⟩
    let K : P := ⟨κ,OpenTuring.SetTheory.Classes.ordinal_in_class X w.criticalOrdinal.toOrdinal⟩
    OpenTuring.SetTheory.Choice.PointedDC P →
    ∀ (s γ β : P), s ∈ C → ClassOrbit H K s w.classMap → Seq s → lh s = (ω : P) →
      γ ∈ cumulativeLevel β → (ω : P) ∈ β → β ∈ K →
      forcedRuleDef.Evalb ![C,γ] →
      ∃ δ : Ordinal P, δ.val ∈ H ∧ β ∈ δ.val ∧ OpenTuring.SetTheory.Rank.SuccClosed δ ∧
        forcedRuleDef.Evalb ![℘ (cumulativeLevel δ.val),γ] := by
  classical
  letI := class_zf X
  let P := ConstructiblePoint X
  let C := basePoint X
  let H : P := ⟨height,OpenTuring.SetTheory.Classes.ordinal_in_class X w.heightOrdinal.toOrdinal⟩
  let K : P := ⟨κ,OpenTuring.SetTheory.Classes.ordinal_in_class X w.criticalOrdinal.toOrdinal⟩
  dsimp only
  intro dc s γ β sC orbit seq len γβ ωβ βκ force
  let J := w.classMap
  let R := cumulativeLevel H
  let h := orbit.heightOrdinal.toOrdinal
  have hEq : h.val = H := rfl
  have rankFacts := w.source_orbit_levels
  have rVal : R.val = W := (congrArg Subtype.val rankFacts.1).trans w.lowerPoint_val
  have power : C = ℘ R := rankFacts.2.symm.trans (OpenTuring.SetTheory.Rank.level_succ h)
  have trX : IsTransitive X := by
    rw [w.carrier]
    exact OpenTuring.SetTheory.Rank.level_transitive w.heightOrdinal.toOrdinal.succ
  have trC : IsTransitive C := (TransitiveClass.transitive_iff C).mpr trX
  have hclosed : OpenTuring.SetTheory.Rank.SuccClosed h := by
    intro i hi
    change (SetTheory.succ i.val).val ∈ H.val
    rw [TransitiveClass.succ_val]
    exact closed ((TransitiveClass.ordinal_iff i.val).mp i.ordinal).toOrdinal hi
  have nat : (ω : P) ⊆ R := by
    intro i hi
    have old : i.val ∈ (ω : V) := ((TransitiveClass.omega_val (P := RelativeConstructible X) TransitiveClass.ContainsOmega.omega_mem)) ▸ (show i.val ∈ (ω : P).val from hi)
    change i.val ∈ R.val
    rw [rVal,w.lowerLevel]
    exact w.naturals_below_height i.val old
  have ωC : (ω : P) ∈ C := power.symm ▸ mem_power_iff.mpr nat
  let βo := (orbit.criticalOrdinal.of_mem βκ).toOrdinal
  have βK : βo < orbit.criticalOrdinal.toOrdinal := βκ
  have packedFixed : J γ = γ := orbit.fixed γ (cumulativeLevel_mono βK.le _ γβ)
  have argIn : γ ∈ R := cumulativeLevel_mono (lt_trans βK (show orbit.criticalOrdinal.toOrdinal < h from orbit.below)).le _ γβ
  have argSubset : γ.val ⊆ X := by
    have raw : γ.val ∈ W := rVal ▸ (show γ.val ∈ R.val from argIn)
    have trW : IsTransitive W := w.lowerLevel.symm ▸ OpenTuring.SetTheory.Rank.level_transitive w.heightOrdinal.toOrdinal
    have WX : W ⊆ X := by
      rw [w.lowerLevel,w.carrier]
      exact cumulativeLevel_mono w.heightOrdinal.toOrdinal.lt_succ.le
    exact subset_trans (trW.transitive _ raw) WX
  obtain ⟨θ,_,least,_,θLimit,_,_,_,_⟩ := w.theta_and_restrictions closed
  have actual : forcedStageTest.eval (· ∈ ·) ![C,γ] := (quoted forcedRuleDef ![C,γ]).mpr force
  obtain ⟨initial,_,stage⟩ := true_at_later_level trX γ (⊥ : Ordinal P) forcedStageTest actual
  have low := reserve_stage_below_theta w.heightOrdinal.toOrdinal closed w.naturals_below_height w.carrier
    forcedStageTest γ θ argSubset least ⟨initial,stage⟩
  obtain ⟨a₀,aθ,first⟩ := firstForcedStage forcedStageTest least.1 low
  have moved : FirstTest forcedStageTest C γ (J a₀) := by
    have yes := (SetTheoryMap.relation w.classMap_elementary (firstTest_defines forcedStageTest) ![C,γ,a₀]).mp first
    change FirstTest forcedStageTest (J C) (J γ) (J a₀) at yes
    rw [show J C = C from w.classMap_carrier,packedFixed] at yes
    exact yes
  have aFixed := firstTest_unique moved first
  let a := SetTheory.succ a₀
  have aOrd := first.1
  have aθ' : a ∈ θ := by
    change a.val ∈ θ.val
    rw [TransitiveClass.succ_val]
    exact θLimit ((TransitiveClass.ordinal_iff a₀).mp aOrd).toOrdinal aθ
  have nonzero : a ≠ ∅ := by
    intro eq
    have member : a₀ ∈ a := mem_succ_self a₀
    exact not_mem_empty (eq ▸ member)
  have fixed : J a = a := by
    have image : J (SetTheory.succ a₀) = SetTheory.succ (J a₀) :=
      SetTheoryMap.preservesFunction w.classMap_elementary succ.defined ![a₀]
    exact image.trans (congrArg SetTheory.succ aFixed)
  have testA : StageTest forcedStageTest C γ a :=
    forced_stage_upward (aOrd.toOrdinal.lt_succ.le) first.2.1
  have extent (t : P) (tH : t ∈ H) : t ⊆ J t := by
    have tOrd := (TransitiveClass.ordinal_iff t).mp (orbit.heightOrdinal.of_mem tH)
    have jOrd : IsOrdinal (J t) := (SetTheoryMap.relation w.classMap_elementary IsOrdinal.defined ![t]).mp
      (orbit.heightOrdinal.of_mem tH)
    exact (TransitiveClass.subset_iff t (J t)).mpr
      (w.ordinal_le_image tOrd.toOrdinal ((TransitiveClass.ordinal_iff _).mp jOrd).toOrdinal (w.classMap_at t))
  let par := peakNames R C H K s
  obtain ⟨M,str,inh,e,zf,levels,p,g,countable,elementary,record,guard,full⟩ :=
    w.full_reserve_extension closed peakActionTest dc θ a par least aθ' nonzero fixed (fun hh pp kk rr computes => by
      have tr := stages_transitive C (least.1.of_mem rr.2.2.2.1).toOrdinal
      exact (peakActionTest_eval hh pp kk R C H K s).mpr
        (peak_action_from_orbit w.classMap_elementary orbit hclosed seq len rfl power tr rr.2.2.2.2.1
          rr.2.2.2.2.2.1 rr.2.2.2.2.2.2.1 computes extent))
  letI : Countable M := countable (inferInstance : Countable P)
  have acrossOne (φ : SetTheorySemisentence 1) (x : P) : φ.Evalb ![x] ↔ φ.Evalb ![e x] := by
    have env : e ∘ (![x] : Fin 1 → P) = ![e x] := by funext i; fin_cases i; rfl
    simpa only [env] using firstOrder_across e elementary φ ![x]
  have acrossTwo (φ : SetTheorySemisentence 2) (x y : P) : φ.Evalb ![x,y] ↔ φ.Evalb ![e x,e y] := by
    have env : e ∘ (![x,y] : Fin 2 → P) = ![e x,e y] := by funext i; fin_cases i <;> rfl
    simpa only [env] using firstOrder_across e elementary φ ![x,y]
  have acrossThree (φ : SetTheorySemisentence 3) (x y z : P) :
      φ.Evalb ![x,y,z] ↔ φ.Evalb ![e x,e y,e z] := by
    have env : e ∘ (![x,y,z] : Fin 3 → P) = ![e x,e y,e z] := by funext i; fin_cases i <;> rfl
    simpa only [env] using firstOrder_across e elementary φ ![x,y,z]
  have eMem (x y : P) : x ∈ y ↔ e x ∈ e y :=
    elementary (.mem 0 1 : Formula 2) ![x,y]
  have eOrdinal (x : P) (ox : IsOrdinal x) : IsOrdinal (e x) :=
    (IsOrdinal.defined.iff ![e x]).mp
      ((acrossOne IsOrdinal.dfn x).mp ((IsOrdinal.defined.iff ![x]).mpr ox))
  have pack : e par = peakNames (e R) (e C) (e H) (e K) (e s) := by
    have pair (x y : P) : e (⟨x,y⟩ₖ : P) = ⟨e x,e y⟩ₖ :=
      (kpair.defined.iff ![e (⟨x,y⟩ₖ : P),e x,e y]).mp
        ((acrossThree kpair.dfn (⟨x,y⟩ₖ : P) x y).mp ((kpair.defined.iff _).mpr rfl))
    simp only [par,peakNames,pair]
  rw [pack] at guard
  obtain ⟨peak,action⟩ := (peakActionTest_eval levels p g (e R) (e C) (e H) (e K) (e s)).mp guard
  have ord : IsOrdinal (e H) := eOrdinal H orbit.heightOrdinal
  let mh := ord.toOrdinal
  have hcl : OpenTuring.SetTheory.Rank.SuccClosed mh := (rankClosed_eval mh).mp
    ((acrossOne rankClosedDef H).mp ((rankClosed_eval h).mpr hclosed))
  have rank : e R = cumulativeLevel (e H) :=
    (cumulativeLevel_defines.iff ![e R,e H]).mp
      ((acrossTwo cumulativeLevelDef R H).mp ((cumulativeLevel_defines.iff ![R,H]).mpr rfl))
  have powerM : e C = ℘ (e R) :=
    (SetTheory.power.defined.iff ![e C,e R]).mp
      ((acrossTwo SetTheory.power.dfn C R).mp ((SetTheory.power.defined.iff ![C,R]).mpr power))
  have ωeq : e (ω : P) = (ω : M) :=
    (ω.defined.iff ![e (ω : P)]).mp
      ((acrossOne isω (ω : P)).mp ((ω.defined.iff ![(ω : P)]).mpr rfl))
  have natM : (ω : M) ⊆ e R := by
    have q := (Subset.defined_isSubsetOf.iff ![e (ω : P),e R]).mp
      ((acrossTwo isSubsetOf (ω : P) R).mp ((Subset.defined_isSubsetOf.iff ![(ω : P),R]).mpr nat))
    rwa [ωeq] at q
  have ωCM : (ω : M) ∈ e C := ωeq ▸ (eMem (ω : P) C).mp ωC
  have ordΘ : IsOrdinal (e θ) := eOrdinal θ least.1
  have stageC : IsTransitive (e C) := (IsTransitive.defined.iff ![e C]).mp
    ((acrossOne IsTransitive.dfn C).mp ((IsTransitive.defined.iff ![C]).mpr trC))
  have dcM : OpenTuring.SetTheory.Choice.PointedDC M := by
    have law := elementary (lower OpenTuring.SetTheory.Choice.pointedSentence id Empty.elim) (![] : Fin 0 → P)
    rw [show e ∘ (![] : Fin 0 → P) = ![] from Subsingleton.elim _ _] at law
    exact (OpenTuring.SetTheory.Choice.models_iff_pointed (V := M)).mp
      ((closed_eval (V := M) OpenTuring.SetTheory.Choice.pointedSentence).mp (law.mp
        ((closed_eval (V := P) OpenTuring.SetTheory.Choice.pointedSentence).mpr ((OpenTuring.SetTheory.Choice.models_iff_pointed (V := P)).mpr dc))))
  have seqFn : s ∈ H ^ (ω : P) := len ▸ seq_function_into seq (fun x hx => by
    obtain ⟨i,edge⟩ := mem_range_iff.mp hx
    exact seq.znth_eq_of_mem edge ▸ orbit.stages i (len ▸ seq.lt_lh_of_mem edge))
  have mapFn := (OpenTuring.SetTheory.Graphs.functionGraph_defines.iff ![e s,e H,e (ω : P)]).mp
    ((acrossThree OpenTuring.SetTheory.Graphs.functionGraph s H (ω : P)).mp
      ((OpenTuring.SetTheory.Graphs.functionGraph_defines.iff ![s,H,(ω : P)]).mpr seqFn))
  rw [ωeq] at mapFn
  have shifts (i : M) (hi : i ∈ (ω : M)) : znth (e s) i ∈ e H := by
    have q : Seq (e s) := ⟨IsFunction.of_mem mapFn,ω,domain_eq_of_mem_function mapFn,inferInstance⟩
    exact (mem_of_mem_functions mapFn (q.znth ((q.lh_eq_of (domain_eq_of_mem_function mapFn)).symm ▸ hi))).2
  have test : StageTest forcedStageTest (e C) (e γ) (e a) :=
    ((stageTest_defines forcedStageTest).iff ![e C,e γ,e a]).mp
      ((acrossThree (stageTestDef forcedStageTest) C γ a).mp
        (((stageTest_defines forcedStageTest).iff ![C,γ,a]).mpr testA))
  have βrank : e (cumulativeLevel β) = cumulativeLevel (e β) :=
    (cumulativeLevel_defines.iff ![e (cumulativeLevel β),e β]).mp
      ((acrossTwo cumulativeLevelDef (cumulativeLevel β) β).mp ((cumulativeLevel_defines.iff _).mpr rfl))
  obtain ⟨δ,bδ,δH,cl,ξ,lower⟩ := reflected_test_from_reserve_record record ordΘ stageC mh rfl hcl rank powerM natM ωCM dcM
    (fun i hi live => (full i hi).choose_spec) peak action ((eMem K H).mp orbit.below) shifts ((eMem s C).mp sC)
    ((eMem β K).mp βκ) (βrank ▸ (eMem γ (cumulativeLevel β)).mp γβ) (ωeq ▸ (eMem (ω : P) β).mp ωβ)
    (eOrdinal a aOrd.toOrdinal.succ.ordinal) forcedStageTest test
  have moved := (forcedLower_eval (e H) (e β) (e γ)).mpr ⟨δ,δH,bδ,cl,ξ,lower⟩
  obtain ⟨d,dH,bd,dcl,i,yes⟩ := (forcedLower_eval H β γ).mp ((acrossThree forcedLowerDef H β γ).mpr moved)
  obtain ⟨c,a,hc,ha,truth⟩ := yes
  have result := forcedRule_out_of_stage (stages_transitive _ i) c a ((quoted forcedRuleDef ![c,a]).mp truth)
  exact ⟨d,dH,bd,dcl,hc ▸ ha ▸ result⟩

/-- Apply the forced rule transfer with a packed parameter anywhere
below the common height. A finite internal iterate raises the critical
point above the supplied rank bound. -/
theorem _root_.OpenTuring.Theory.I0.Iteration.Witness.forced_rule_reflects_small [Countable V]
    {height κ W X U seed : V} (w : Witness height κ W X U seed)
    (closed : OpenTuring.SetTheory.Rank.SuccClosed w.heightOrdinal.toOrdinal) :
    letI := class_zf X
    let P := ConstructiblePoint X
    let C := basePoint X
    let H : P := ⟨height,OpenTuring.SetTheory.Classes.ordinal_in_class X w.heightOrdinal.toOrdinal⟩
    let K : P := ⟨κ,OpenTuring.SetTheory.Classes.ordinal_in_class X w.criticalOrdinal.toOrdinal⟩
    OpenTuring.SetTheory.Choice.PointedDC P →
    ∀ (s x β : P), s ∈ C → ClassOrbit H K s w.classMap → Seq s → lh s = (ω : P) →
      x ∈ cumulativeLevel β → (ω : P) ∈ β → β ∈ H → forcedRuleDef.Evalb ![C,x] →
      ∃ δ : Ordinal P, δ.val ∈ H ∧ β ∈ δ.val ∧ OpenTuring.SetTheory.Rank.SuccClosed δ ∧
        forcedRuleDef.Evalb ![℘ (cumulativeLevel δ.val),x] := by
  letI := class_zf X
  let P := ConstructiblePoint X
  dsimp only
  intro dc s x β sC orbit seq len xβ ωβ βH force
  have trace := orbit_trace_of_class w s sC seq len orbit
  obtain ⟨ν,μ,g,t,βν,raised,tail⟩ := raise_critical_along_orbit w closed trace (show β.val ∈ height from βH)
  have same : w.heightOrdinal.toOrdinal = raised.heightOrdinal.toOrdinal := Ordinal.ext rfl
  let v : P := ⟨t,class_mem (base_in_class X) tail.1⟩
  obtain ⟨tailSeq,tailLen,orbit'⟩ := class_orbit_of_trace raised tail
  exact raised.forced_rule_reflects (same ▸ closed) dc v x β tail.1 orbit' tailSeq tailLen xβ ωβ βν force

private theorem forced_closed {M : Type} [SetStructure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    (e : MembershipEndEmbedding V M) (h : Ordinal V) (closed : OpenTuring.SetTheory.Rank.SuccClosed h) :
    OpenTuring.SetTheory.Rank.SuccClosed (e.map_ordinal h.val h.ordinal).toOrdinal := by
  intro b bh
  obtain ⟨a,ha,eq⟩ := (e.mem_image_iff b.val h.val).mp bh
  let k := (h.ordinal.of_mem ha).toOrdinal
  have member : (k.succ : Ordinal V).val ∈ h.val := closed k ha
  change SetTheory.succ b.val ∈ e.toEmbedding h.val
  rw [eq,← e.map_succ]
  exact (e.mem_iff _ _).mpr member

set_option maxHeartbeats 900000 in
/-- Short rank choice in the small generic extension implies choice on
its entire successor carrier in the prefix extension of the
constructible model. -/
theorem _root_.OpenTuring.Theory.I0.Iteration.Witness.prefix_carrier_choice_from_reflection [Countable V]
    {height κ W X U seed : V} (w : Witness height κ W X U seed)
    (closed : OpenTuring.SetTheory.Rank.SuccClosed w.heightOrdinal.toOrdinal) :
    letI := class_zf X
    let P := ConstructiblePoint X
    let C := basePoint X
    let H : P := ⟨height,OpenTuring.SetTheory.Classes.ordinal_in_class X w.heightOrdinal.toOrdinal⟩
    let K : P := ⟨κ,OpenTuring.SetTheory.Classes.ordinal_in_class X w.criticalOrdinal.toOrdinal⟩
    let h := ((TransitiveClass.ordinal_iff H).mpr w.heightOrdinal).toOrdinal
    OpenTuring.SetTheory.Choice.PointedDC P →
    ∀ (s : P), s ∈ C → ClassOrbit H K s w.classMap → Seq s → lh s = (ω : P) →
    ∀ (γ : Ordinal P), γ < h → ∀ Q o one : P, Q ∈ cumulativeLevel h.val → o ∈ cumulativeLevel h.val →
    (∀ b ∈ h.val, ∃ μ : Ordinal P, b ∈ μ.val ∧ μ < h ∧
      OpenTuring.SetTheory.Rank.SuccClosed μ ∧ RegularLength μ.val ∧ Q ∈ cumulativeLevel μ.val) →
    ∀ (laws : Iteration.OrderLaws Q o one) (G : GroundGeneric Q (Refines o)),
      letI := generic_extension_zf laws.2.1 G laws.1 laws.2.2.1 laws.2.2.2
      let j := check laws.2.1 G laws.1 one
      (∀ δ : Ordinal P, γ < δ → δ < h → OpenTuring.SetTheory.Rank.SuccClosed δ →
        OrdinalChoice.HistoryChoiceOn (j γ.val) (℘ (cumulativeLevel (j δ.val)))) →
      OrdinalChoice.HistoryChoiceOn (j γ.val) (℘ (cumulativeLevel (j h.val))) := by
  letI := class_zf X
  let P := ConstructiblePoint X
  let C := basePoint X
  let H : P := ⟨height,OpenTuring.SetTheory.Classes.ordinal_in_class X w.heightOrdinal.toOrdinal⟩
  let h := ((TransitiveClass.ordinal_iff H).mpr w.heightOrdinal).toOrdinal
  dsimp only
  intro dc s sC orbit seq len γ γh Q o one qIn oIn supply laws G short
  letI := generic_extension_zf laws.2.1 G laws.1 laws.2.2.1 laws.2.2.2
  let e := checkEmbedding laws.2.1 G laws.1 laws.2.2.1 laws.2.2.2
  let j := check laws.2.1 G laws.1 one
  let h' := (e.map_ordinal h.val h.ordinal).toOrdinal
  let γ' := (e.map_ordinal γ.val γ.ordinal).toOrdinal
  have hClosed : OpenTuring.SetTheory.Rank.SuccClosed h := by
    intro a ha
    change (SetTheory.succ a.val).val ∈ H.val
    rw [TransitiveClass.succ_val]
    exact closed ((TransitiveClass.ordinal_iff a.val).mp a.ordinal).toOrdinal ha
  have rankFacts := w.source_orbit_levels
  have cPower : C = ℘ (cumulativeLevel h.val) := rankFacts.2.symm.trans (OpenTuring.SetTheory.Rank.level_succ h)
  have qW := (OpenTuring.SetTheory.Rank.level_transitive h).transitive _ qIn
  have γh' : γ' < h' := (e.mem_iff _ _).mpr γh
  apply (history_choice_iff_bounded_tables h' γ' (forced_closed e h hClosed)
    (subset_trans γh'.le (OpenTuring.SetTheory.Rank.ordinal_subset_level h'))).mpr
  intro r _
  by_contra fail
  obtain ⟨p,hp,bad⟩ := forcedRule_of_failure laws G h hClosed qW supply ⟨r,fail⟩
  let χ := checkName one γ.val
  let x := packedPrefix Q o p χ
  have χW : χ ∈ cumulativeLevel h.val :=
    lower_rank_name_bounds h hClosed supply h.val h.lt_succ χ
      (check_in_rankNames laws.2.2.1 h γ.val (OpenTuring.SetTheory.Rank.ordinal_subset_level h _ γh))
  have pW : p ∈ cumulativeLevel h.val := qW p (G.condition p hp)
  have xW : x ∈ cumulativeLevel h.val := pair_at_limit h hClosed (pair_at_limit h hClosed qIn oIn)
    (pair_at_limit h hClosed pW χW)
  obtain ⟨a,ah,xSub⟩ := (OpenTuring.SetTheory.Rank.mem_cumulativeLevel h).mp xW
  let index : Ordinal P := ⟨a,h.ordinal.of_mem ah⟩
  let b := max index (max γ (Ordinal.ω (V := P)))
  have oBelow : Ordinal.ω (V := P) < h := lt_trans
    (RankGround.omega_below_critical w.classMap_elementary orbit.criticalOrdinal.toOrdinal orbit.rises orbit.fixed) orbit.below
  have bh : b < h := max_lt ah (max_lt γh oBelow)
  let β := b.succ
  have βh : β < h := hClosed b bh
  have γβ : γ < β := lt_of_le_of_lt (le_trans (le_max_left γ (Ordinal.ω (V := P))) (le_max_right _ _)) b.lt_succ
  have ωβ : (ω : P) ∈ β.val :=
    lt_of_le_of_lt (le_trans (le_max_right γ (Ordinal.ω (V := P))) (le_max_right _ _)) b.lt_succ
  have bound : index ≤ b := le_max_left index (max γ (Ordinal.ω (V := P)))
  have xβ : x ∈ cumulativeLevel β.val := (OpenTuring.SetTheory.Rank.mem_cumulativeLevel β).mpr
    ⟨b.val,b.lt_succ,subset_trans xSub (cumulativeLevel_mono bound)⟩
  have source : forcedRuleDef.Evalb ![C,x] := cPower.symm ▸ bad
  obtain ⟨δ,δh,βδ,dClosed,smaller⟩ :=
    w.forced_rule_reflects_small closed dc s x β.val sC orbit seq len xβ ωβ βh source
  have sdc := short δ (lt_trans γβ (show β < δ from βδ)) δh dClosed
  obtain ⟨badRule,badness⟩ := forcedRule_sound laws G hp δ dClosed smaller
  let d' := (e.map_ordinal δ.val δ.ordinal).toOrdinal
  have γd' : γ' ≤ d' := le_of_lt ((e.mem_iff _ _).mpr (lt_trans γβ (show β < δ from βδ)))
  exact badness (solves_table_of_history_choice d' γ' (forced_closed e δ dClosed)
    (subset_trans γd' (OpenTuring.SetTheory.Rank.ordinal_subset_level d')) sdc badRule)

end OpenTuring.Theory.I0.Iteration.InverseReflection
