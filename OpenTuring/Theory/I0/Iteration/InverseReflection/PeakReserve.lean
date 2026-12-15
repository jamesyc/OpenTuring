module
public import OpenTuring.SetTheory.Recursion.FoundationSequences
public import OpenTuring.Theory.I0.Iteration.InverseReflection.PeakAction
public import OpenTuring.Theory.I0.Iteration.InverseReflection.ReserveModel
public import OpenTuring.Theory.I0.Iteration.Limit.LimitOrbitTransfer

/-! Transport of the orbit, its fixed successor stage, and the reserve data.
The reflected test and its parameter bound belong to the callers. -/
public section

namespace OpenTuring.Theory.I0.Iteration.InverseReflection

open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory OpenTuring.SetTheory.Graphs OpenTuring.OmegaInterpretation
open OpenTuring.SetTheory.Classes (ConstructiblePoint basePoint class_zf TransitiveClass
  relativeConstructibleStage RelativeConstructible stages_transitive)
open OpenTuring.SetTheory.Coding.AssignmentCode (Domain)
open OpenTuring.SetTheory.Rank (cumulativeLevel cumulativeLevelDef cumulativeLevel_defines)
open OpenTuring.SetTheory.Recursion (seq_function_into)
open OpenTuring.FirstOrder.MembershipFragment
open OpenTuring.Theory.I0.Iteration

attribute [local instance] stageSetStructure
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

@[expose] def rankClosedDef : SetTheorySemisentence 1 :=
  “H. ∀ a ∈ H, ∃ b ∈ H, !succ.dfn b a”

theorem rankClosed_eval (h : Ordinal V) :
    rankClosedDef.Evalb ![h.val] ↔ OpenTuring.SetTheory.Rank.SuccClosed h := by
  simp [rankClosedDef,OpenTuring.SetTheory.Rank.SuccClosed,succ.defined.iff,Matrix.comp_vecCons',Function.comp_def,
    Matrix.vec_single_eq_const]
  exact ⟨fun a i hi => a i.val hi,fun a i hi => a (h.ordinal.of_mem hi).toOrdinal hi⟩

/-- The common inputs to both reflection theorems in the target model. -/
structure PeakReserve (C a θ seed h p g W H K s β : V) : Prop where
  record : ReserveRecord C a θ seed h p g
  theta : IsOrdinal θ
  transitive : IsTransitive C
  height : IsOrdinal H
  closed : OpenTuring.SetTheory.Rank.SuccClosed height.toOrdinal
  rank : W = cumulativeLevel H
  power : C = ℘ W
  naturals : (ω : V) ⊆ W
  omega : (ω : V) ∈ C
  dc : OpenTuring.SetTheory.Choice.PointedDC V
  full : ∀ d, (d = p ∨ ∃ n ∈ (ω : V), d = znth h (SetTheory.succ n)) →
    ∀ live : Nonempty (Domain (fun x y : V => x ∈ y) (relativeConstructibleStage C d)),
      letI := live
      (Domain (fun x y : V => x ∈ y) (relativeConstructibleStage C d))↓[ℒₛₑₜ] ⊧* 𝗭𝗙
  peak : CriticalFactor (relativeConstructibleStage C p) K g
  action : FactorAction (value g) W C H s ∅ K
  below : K ∈ H
  shifts : ∀ i ∈ (ω : V), znth s i ∈ H
  sequence : s ∈ C
  bound : β ∈ K
  infinite : (ω : V) ∈ β

/-- Closure of the named height in the source class. -/
theorem source_height_closed {X : V} [(ConstructiblePoint X)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    {H : ConstructiblePoint X} (ord : IsOrdinal H) (ambient : IsOrdinal H.val)
    (closed : OpenTuring.SetTheory.Rank.SuccClosed ambient.toOrdinal) :
    OpenTuring.SetTheory.Rank.SuccClosed ord.toOrdinal := by
  intro i hi
  change (SetTheory.succ i.val).val ∈ H.val
  rw [TransitiveClass.succ_val]
  exact closed ((TransitiveClass.ordinal_iff i.val).mp i.ordinal).toOrdinal hi

set_option maxHeartbeats 1800000 in
/-- Realize all the reserve stages in a single elementary extension.
No assumption about a bad rule, a forcing test, or the rank of its parameter
is needed here. The extension is countable whenever the source is. -/
theorem peak_reserve_extension {height κ W X U seed : V} (w : Witness height κ W X U seed)
    (closed : OpenTuring.SetTheory.Rank.SuccClosed w.heightOrdinal.toOrdinal) :
    letI := class_zf X
    let P := ConstructiblePoint X
    let C := basePoint X
    let H : P := ⟨height,OpenTuring.SetTheory.Classes.ordinal_in_class X w.heightOrdinal.toOrdinal⟩
    let K : P := ⟨κ,OpenTuring.SetTheory.Classes.ordinal_in_class X w.criticalOrdinal.toOrdinal⟩
    OpenTuring.SetTheory.Choice.PointedDC P →
    ∀ (s β θ a₀ : P), s ∈ C → ClassOrbit H K s w.classMap → Seq s → lh s = (ω : P) →
      (ω : P) ∈ β → β ∈ K → CarrierTheta C θ →
      (∀ α : Ordinal V, α.val ∈ θ.val → α.succ.val ∈ θ.val) →
      a₀ ∈ θ → IsOrdinal a₀ → w.classMap a₀ = a₀ →
      ∃ (M : Type) (_ : SetStructure M) (_ : Nonempty M) (e : P → M) (_ : M↓[ℒₛₑₜ] ⊧* 𝗭𝗙) (levels p g : M),
        (Countable P → Countable M) ∧
        (∀ {n : Nat} (φ : Formula n) (v : Fin n → P), φ.eval (· ∈ ·) v ↔ φ.eval (· ∈ ·) (e ∘ v)) ∧
        IsOrdinal (e (SetTheory.succ a₀)) ∧
        PeakReserve (e C) (e (SetTheory.succ a₀)) (e θ) (e ⟨seed,w.proper⟩)
          levels p g (e (cumulativeLevel H)) (e H) (e K) (e s) (e β) := by
  classical
  let := class_zf X
  let P := ConstructiblePoint X
  let C := basePoint X
  let H : P := ⟨height,OpenTuring.SetTheory.Classes.ordinal_in_class X w.heightOrdinal.toOrdinal⟩
  let K : P := ⟨κ,OpenTuring.SetTheory.Classes.ordinal_in_class X w.criticalOrdinal.toOrdinal⟩
  dsimp only
  intro dc s β θ a₀ sC orbit seq len ωβ βκ least θLimit aθ aOrd aFixed
  let J := w.classMap
  let R := cumulativeLevel H
  let h := orbit.heightOrdinal.toOrdinal
  have rankFacts := w.source_orbit_levels
  have rVal : R.val = W := (congrArg Subtype.val rankFacts.1).trans w.lowerPoint_val
  have power : C = ℘ R := rankFacts.2.symm.trans (OpenTuring.SetTheory.Rank.level_succ h)
  have trX : IsTransitive X := by
    rw [w.carrier]
    exact OpenTuring.SetTheory.Rank.level_transitive w.heightOrdinal.toOrdinal.succ
  have trC : IsTransitive C := (TransitiveClass.transitive_iff C).mpr trX
  have hclosed := source_height_closed orbit.heightOrdinal w.heightOrdinal closed
  have nat : (ω : P) ⊆ R := by
    intro i hi
    have old : i.val ∈ (ω : V) := ((TransitiveClass.omega_val (P := RelativeConstructible X) TransitiveClass.ContainsOmega.omega_mem)) ▸ (show i.val ∈ (ω : P).val from hi)
    change i.val ∈ R.val
    rw [rVal,w.lowerLevel]
    exact w.naturals_below_height i.val old
  have ωC : (ω : P) ∈ C := power.symm ▸ mem_power_iff.mpr nat
  let a := SetTheory.succ a₀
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
  exact ⟨M,str,inh,e,zf,levels,p,g,countable,elementary,eOrdinal a aOrd.toOrdinal.succ.ordinal,
    record,ordΘ,stageC,ord,hcl,rank,powerM,natM,ωCM,dcM,fun i hi _ => (full i hi).choose_spec,
    peak,action,(eMem K H).mp orbit.below,shifts,(eMem s C).mp sC,(eMem β K).mp βκ,
    ωeq ▸ (eMem (ω : P) β).mp ωβ⟩

end OpenTuring.Theory.I0.Iteration.InverseReflection
