module
public import OpenTuring.SetTheory.Classes.TransitiveClassStages
public import OpenTuring.Theory.I0.Iteration.InverseReflection.OrdinalCode
public import OpenTuring.Theory.I0.Iteration.Theta
public import OpenTuring.SetTheory.Rank.CarrierPairs

public section

open OpenTuring.SetTheory.Classes (relativeConstructibleStage relativeConstructibleStage_defines stages_subset)

open OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Classes (TransitiveClass)
open OpenTuring.SetTheory.Classes (ConstructiblePoint basePoint class_zf containing_parameters)

namespace OpenTuring.Theory.I0.Iteration.InverseReflection
open OpenTuring.SetTheory (MembershipEndEmbedding)
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.FirstOrder.MembershipFragment (Formula)
open OpenTuring.SetTheory.Coding.AssignmentCode (Domain)

open OpenTuring.SetTheory.Rank (cumulativeLevel)
open OpenTuring.SetTheory.Classes (relativeConstructibleStageDef)
open OpenTuring.SetTheory.Forcing OpenTuring.FirstOrder.MembershipFragment OpenTuring.SetTheory.RelativeHierarchy OpenTuring.SetTheory.RankStage OpenTuring.Theory.I0.Iteration
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- The next stage contains a chart onto the specified stage, all its
parameters, and its index. This is absolute between transitive ZF hulls. -/
@[expose] def NextChart (C α β : V) : Prop :=
  IsOrdinal β ∧ α ∈ β ∧ let S := relativeConstructibleStage C α; let T := relativeConstructibleStage C β
    C ∈ T ∧ α ∈ T ∧ S ∈ T ∧ ∃ q ∈ T, q ∈ S ^ C ∧ range q = S

def nextChartDef : SetTheorySemisentence 3 :=
  “C α β. !IsOrdinal.dfn β ∧ α ∈ β ∧ ∃ S T, !relativeConstructibleStageDef S C α ∧ !relativeConstructibleStageDef T C β ∧
    C ∈ T ∧ α ∈ T ∧ S ∈ T ∧ ∃ q ∈ T, !OpenTuring.SetTheory.Graphs.functionGraph q S C ∧ !range.dfn S q”

theorem nextChart_defines : ℒₛₑₜ-relation₃[V] NextChart via nextChartDef :=
  .mk fun v => by simp [nextChartDef,NextChart,IsOrdinal.defined.iff,relativeConstructibleStage_defines.iff,OpenTuring.SetTheory.Graphs.functionGraph_defines.iff,
    range.defined.iff,Matrix.comp_vecCons',Function.comp_def,Matrix.vec_single_eq_const,eq_comm]

private def chartSource (φ : Formula 2) : SetTheorySemisentence 2 :=
  let test := stageTestDef φ
  “C A. ∃ α β, !ordinalParameterDef C A α ∧ !nextChartDef C α β ∧ !test C α β”

private def chartTarget (φ : Formula 2) : SetTheorySemisentence 3 :=
  let test := stageTestDef φ
  “C A θ. ∃ α, !ordinalParameterDef C A α ∧ ∃ β ∈ θ, !nextChartDef C α β ∧ !test C α β”

private theorem chartSource_eval (φ : Formula 2) (C A : V) : (chartSource φ).Evalb ![C,A] ↔
    ∃ a b, OrdinalParameter C A a ∧ NextChart C a b ∧ StageTest φ C a b := by
  simp [chartSource,ordinalParameter_defines.iff,nextChart_defines.iff,(stageTest_defines φ).iff,
    Matrix.comp_vecCons',Function.comp_def,Matrix.vec_single_eq_const]

private theorem chartTarget_eval (φ : Formula 2) (C A θ : V) : (chartTarget φ).Evalb ![C,A,θ] ↔
    ∃ a, OrdinalParameter C A a ∧ ∃ b ∈ θ, NextChart C a b ∧ StageTest φ C a b := by
  simp [chartTarget,ordinalParameter_defines.iff,nextChart_defines.iff,(stageTest_defines φ).iff,
    Matrix.comp_vecCons',Function.comp_def,Matrix.vec_single_eq_const]

private theorem map_onto {M : Type} [SetStructure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙] (j : MembershipEndEmbedding V M)
    {q C D : V} (fn : q ∈ D ^ C) (onto : range q = D) : range (j.toEmbedding q) = j.toEmbedding D := by
  apply subset_antisymm (range_subset_of_mem_function (j.map_function fn))
  intro y hy
  obtain ⟨b,hb,rfl⟩ := (j.mem_image_iff y D).mp hy
  obtain ⟨a,entry⟩ := mem_range_iff.mp (onto.symm ▸ hb)
  exact mem_range_of_kpair_mem ((j.edge_iff _ _ _).mpr entry)

private theorem NextChart.map {M : Type} [SetStructure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙] (j : MembershipEndEmbedding V M)
    {C a b : V} (tr : IsTransitive C) (ord : IsOrdinal a) (chart : NextChart C a b) :
    NextChart (j.toEmbedding C) (j.toEmbedding a) (j.toEmbedding b) := by
  let f := j.toEmbedding
  obtain ⟨ob,lt,cIn,aIn,sIn,q,qIn,fn,onto⟩ := chart
  refine ⟨j.map_ordinal b ob,(j.mem_iff _ _).mpr lt,?_⟩
  dsimp only
  have sa : j.toEmbedding (relativeConstructibleStage C a) = relativeConstructibleStage (j.toEmbedding C) (j.toEmbedding a) := OpenTuring.SetTheory.MembershipEndEmbedding.map_relative_stage j C tr ord.toOrdinal
  have sb : j.toEmbedding (relativeConstructibleStage C b) = relativeConstructibleStage (j.toEmbedding C) (j.toEmbedding b) := OpenTuring.SetTheory.MembershipEndEmbedding.map_relative_stage j C tr ob.toOrdinal
  rw [← sa,← sb]
  exact ⟨(j.mem_iff _ _).mpr cIn,(j.mem_iff _ _).mpr aIn,(j.mem_iff _ _).mpr sIn,
    f q,(j.mem_iff _ _).mpr qIn,j.map_function fn,map_onto j fn onto⟩

attribute [local instance] stageSetStructure

/-- A coded index with any higher chart admits such a chart in a stage
below Θ. The prewellorder on the carrier keeps the index unchanged by
collapse, though the chart itself is allowed to change. -/
theorem localize_chart {X : V} (φ : Formula 2) (height : Ordinal V) (closed : OpenTuring.SetTheory.Rank.SuccClosed height)
    (naturals : (ω : V) ⊆ cumulativeLevel height.val) (carrier : X = cumulativeLevel height.succ.val) :
    letI := class_zf X
    let C := basePoint X
    ∀ A θ a b : ConstructiblePoint X, A ⊆ C → CarrierTheta C θ → OrdinalParameter C A a → NextChart C a b → StageTest φ C a b →
      ∃ β ∈ θ, NextChart C a β ∧ StageTest φ C a β := by
  letI := class_zf X
  let C := basePoint X
  dsimp only
  intro A θ a b sub least code chart law
  have holds := (chartSource_eval φ C A).mpr ⟨a,b,code,chart,law⟩
  have q : (lower (chartSource φ) id Empty.elim).eval (· ∈ ·) ![C,A] ↔ (chartSource φ).Evalb ![C,A] := by
    simpa only [Function.comp_id,Empty.eq_elim,Semiformula.Evalb.eq_1] using lower_eval (chartSource φ) id Empty.elim ![C,A]
  have out := pointed_hull_consequence height closed naturals carrier (lower (chartSource φ) id Empty.elim) (chartTarget φ)
    (fun M inst inh zf T live full trans _ c p θ cTrans bounded h => by
      have read : (lower (chartSource φ) id Empty.elim).eval (fun x y : Domain (fun a b : M => a ∈ b) T => x ∈ y) ![c,p] ↔
          (chartSource φ).Evalb ![c,p] := by
        simpa only [Function.comp_id,Empty.eq_elim,Semiformula.Evalb.eq_1] using lower_eval (chartSource φ) id Empty.elim ![c,p]
      obtain ⟨u,v,ord,next,test⟩ := (chartSource_eval φ c p).mp (read.mp h)
      let P (x : M) := x ∈ T
      letI : TransitiveClass P := ⟨fun h mem => trans.transitive _ h _ mem,by unfold P; definability⟩
      letI : Nonempty (Subtype P) := ⟨c⟩
      letI : (Subtype P)↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := full
      let j : MembershipEndEmbedding (Subtype P) M :=
        { toFun := Subtype.val
          inj' := Subtype.val_injective
          mem_image := fun y x => ⟨fun h => ⟨⟨y,TransitiveClass.mem x.property h⟩,h,rfl⟩,fun ⟨z,hz,e⟩ => e.symm ▸ hz⟩ }
      exact (chartTarget_eval φ c.val p.val θ).mpr ⟨u.val,ord.map j,v.val,bounded _ v.property ((TransitiveClass.ordinal_iff (P := P) v).mp next.1),
        next.map j ((TransitiveClass.transitive_iff c).mpr cTrans) ord.1,
        true_in_mapped_set j φ ((TransitiveClass.transitive_iff c).mpr cTrans) next.1.toOrdinal test⟩)
    A θ ((TransitiveClass.subset_iff A C).mp sub) least (q.mpr holds)
  obtain ⟨a',ac,β,small,next⟩ := (chartTarget_eval φ C A θ).mp out
  exact ⟨β,small,ordinalParameter_unique ac code ▸ next⟩

/-- Chart enclosure below Θ is available for every positive earlier
index. No initial chart is assumed fixed, and the enclosing index itself
can subsequently be selected as the least one. -/
theorem next_chart_below_theta {X : V} (φ : Formula 2) (height : Ordinal V) (closed : OpenTuring.SetTheory.Rank.SuccClosed height)
    (naturals : (ω : V) ⊆ cumulativeLevel height.val) (carrier : X = cumulativeLevel height.succ.val) :
    letI := class_zf X
    let Point := ConstructiblePoint X
    let C := basePoint X
    ∀ (θ : Point), CarrierTheta C θ → ∀ a ∈ θ, a ≠ ∅ → φ.eval (· ∈ ·) ![C,a] → ∃ β ∈ θ, NextChart C a β ∧ StageTest φ C a β := by
  letI := class_zf X
  let Point := ConstructiblePoint X
  let C := basePoint X
  dsimp only
  intro θ least a ha nz truth
  obtain ⟨p,pf,po⟩ := (least.2.2 a ha).resolve_left nz
  have ord := least.1.of_mem ha
  let α := ((TransitiveClass.ordinal_iff a).mp ord).toOrdinal
  have raw := (class_function_iff p C a).mp pf
  have onto := (class_range_val p).symm.trans (congrArg Subtype.val po)
  obtain ⟨g,known,gfn,gonto⟩ := carrier_enumerates_small_stage height α α le_rfl closed naturals carrier p raw onto
  let q : Point := ⟨g,known⟩
  let D := relativeConstructibleStage C a
  have tr : IsTransitive X := carrier.symm ▸ OpenTuring.SetTheory.Rank.level_transitive height.succ
  have dVal : D.val = relativeConstructibleStage X a.val :=
    TransitiveClass.stage_val_at_ambient_ordinal C tr (OpenTuring.SetTheory.Classes.ordinal_in_class X) α
  have fn : q ∈ D ^ C := (class_function_iff q C D).mpr (dVal.symm ▸ gfn)
  have eq : range q = D := Subtype.ext ((class_range_val q).trans (gonto.trans dVal.symm))
  let name (x : Point) : ConstructiblePoint C := ⟨x,(TransitiveClass.constructible_iff C tr (OpenTuring.SetTheory.Classes.ordinal_in_class X) x).mpr x.property⟩
  obtain ⟨ξ,inc⟩ := containing_parameters (![name C,name a,name D,name q] : Fin 4 → ConstructiblePoint C)
  obtain ⟨big,higher,law⟩ := true_at_later_level tr a (max ξ ord.toOrdinal) φ truth
  have grow := stages_subset C (le_trans (le_max_left ξ ord.toOrdinal) (le_of_lt higher))
  have above : a ∈ big.val := lt_of_le_of_lt (le_max_right ξ ord.toOrdinal) higher
  have chart : NextChart C a big.val := ⟨big.ordinal,above,grow C (inc 0),grow a (inc 1),grow D (inc 2),q,grow q (inc 3),fn,eq⟩
  have packs (x : Point) (hx : x ∈ C) (y : Point) (hy : y ∈ C) : taggedPair (0 : Point) 1 x y ∈ C := by
    change (taggedPair (0 : Point) 1 x y).val ∈ X
    rw [class_taggedPair_val,show (0 : Point).val = (0 : V) from TransitiveClass.ofNat_val 0,
      show (1 : Point).val = (1 : V) from TransitiveClass.ofNat_val 1]
    apply (congrArg (fun z => taggedPair (0 : V) 1 x.val y.val ∈ z) carrier).mpr
    exact taggedPair_rank height closed (naturals _ zero_mem_ω) (naturals _ (ofNat_mem_ω 1))
      ((congrArg (fun z => x.val ∈ z) carrier).mp hx) ((congrArg (fun z => y.val ∈ z) carrier).mp hy)
  obtain ⟨A,sub,code⟩ := ordinalParameter_exists ord pf po packs
  exact localize_chart φ height closed naturals carrier A θ a big.val sub least code chart law

end OpenTuring.Theory.I0.Iteration.InverseReflection
