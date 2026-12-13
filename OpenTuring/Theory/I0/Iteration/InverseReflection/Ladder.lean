module
public import OpenTuring.SetTheory.Recursion.FoundationIteration
public import OpenTuring.SetTheory.Recursion.FoundationSequences
public import OpenTuring.Theory.I0.Iteration.InverseReflection.ChartBounds
public import OpenTuring.Theory.I0.Iteration.InverseReflection.Clock
public import OpenTuring.Theory.I0.Iteration.Hulls.StableHullIteration

public section


open OpenTuring.SetTheory.Recursion (seq_function_into)

open OpenTuring.SetTheory.Classes (RelativeConstructible)

open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory.Choice (definable_ordinal_selector)

open OpenTuring.SetTheory OpenTuring.SetTheory.Choice
open OpenTuring.SetTheory.Graphs

open OpenTuring.SetTheory.Classes (ConstructiblePoint basePoint class_zf TransitiveClass)

namespace OpenTuring.Theory.I0.Iteration.InverseReflection
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.FirstOrder.MembershipFragment (Formula)
open OpenTuring.SetTheory.Rank (cumulativeLevel_mono)
open OpenTuring.Theory.I0.Iteration OpenTuring.SetTheory.RelativeHierarchy OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.OrdinalChoice
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

@[expose] def AdequateStep (φ : Formula 2) (C a b : V) : Prop := NextChart C a b ∧ StageTest φ C a b

private def adequateStepDef (φ : Formula 2) : SetTheorySemisentence 3 :=
  let test := stageTestDef φ
  “C a b. !nextChartDef C a b ∧ !test C a b”

private theorem adequateStep_defines (φ : Formula 2) : ℒₛₑₜ-relation₃[V] (AdequateStep φ) via adequateStepDef φ :=
  .mk fun v => by simp [adequateStepDef,AdequateStep,nextChart_defines.iff,(stageTest_defines φ).iff,
    Matrix.comp_vecCons',Function.comp_def,Matrix.vec_single_eq_const]

@[expose] def LeastStep (φ : Formula 2) (C a b : V) : Prop := AdequateStep φ C a b ∧ ∀ z ∈ b, ¬AdequateStep φ C a z

private def leastStepDef (φ : Formula 2) : SetTheorySemisentence 3 :=
  let step := adequateStepDef φ
  “C a b. !step C a b ∧ ∀ x ∈ b, ¬!step C a x”

private theorem leastStep_defines (φ : Formula 2) : ℒₛₑₜ-relation₃[V] (LeastStep φ) via leastStepDef φ :=
  .mk fun v => by simp [leastStepDef,LeastStep,(adequateStep_defines φ).iff,Matrix.comp_vecCons',Function.comp_def,Matrix.vec_single_eq_const]

@[expose] def ChartLadder (φ : Formula 2) (C a h : V) : Prop :=
  Seq h ∧ lh h = (ω : V) ∧ znth h 0 = a ∧ ∀ i ∈ (ω : V), LeastStep φ C (znth h i) (znth h (SetTheory.succ i))

private def chartLadderDef (φ : Formula 2) : SetTheorySemisentence 3 :=
  let step := leastStepDef φ
  “C a h. !seq.dfn h ∧ ∃ N z, !isω N ∧ !lh.dfn N h ∧ !isEmpty z ∧ !znth.dfn a h z ∧
    ∀ i ∈ N, ∃ k x y, !succ.dfn k i ∧ !znth.dfn x h i ∧ !znth.dfn y h k ∧ !step C x y”

private theorem chartLadder_defines (φ : Formula 2) : ℒₛₑₜ-relation₃[V] (ChartLadder φ) via chartLadderDef φ := by
  have empty : Defined (fun v : Fin 1 → V => v 0 = ∅) isEmpty :=
    .mk fun v => by simpa [isEmpty,SetTheory.IsEmpty] using (isEmpty_iff_eq_empty (x := v 0))
  exact .mk fun v => by simp [chartLadderDef,ChartLadder,seq.defined.iff,ω.defined.iff,lh.defined.iff,empty.iff,
    znth.defined.iff,succ.defined.iff,(leastStep_defines φ).iff,Matrix.comp_vecCons',Function.comp_def,Matrix.vec_single_eq_const,zero_def,eq_comm]

private theorem leastStep_unique {φ : Formula 2} {C a b d : V} (h : LeastStep φ C a b) (k : LeastStep φ C a d) : b = d := by
  rcases lt_trichotomy h.1.1.1.toOrdinal k.1.1.1.toOrdinal with lt | eq | gt
  · exact (k.2 _ lt h.1).elim
  · exact congrArg Ordinal.val eq
  · exact (h.2 _ gt k.1).elim

theorem chartLadder_unique {φ : Formula 2} {C a h g : V} (left : ChartLadder φ C a h) (right : ChartLadder φ C a g) : h = g := by
  have same : ∀ i ∈ (ω : V), znth h i = znth g i := by
    apply naturalNumber_induction (fun i => znth h i = znth g i) (by definability) (left.2.2.1.trans right.2.2.1.symm)
    intro i hi ih
    have step := left.2.2.2 i hi
    rw [ih] at step
    exact leastStep_unique step (right.2.2.2 i hi)
  apply left.1.lh_ext right.1 (left.2.1.trans right.2.1.symm)
  intro i x y l r
  exact (left.1.znth_eq_of_mem l).symm.trans ((same i (left.2.1 ▸ left.1.lt_lh_of_mem l)).trans (right.1.znth_eq_of_mem r))

/-- Iterate the least adequate stage. Each internal successor is still
below Θ because some adequate successor below Θ exists. -/
theorem chart_ladder_exists (φ : Formula 2) (C θ a : V) (ord : IsOrdinal θ) (small : a ∈ θ) (nonzero : a ≠ ∅)
    (supply : ∀ b ∈ θ, b ≠ ∅ → ∃ y ∈ θ, AdequateStep φ C b y) :
    ∃ h ∈ θ ^ (ω : V), ChartLadder φ C a h := by
  have defStep : ℒₛₑₜ-relation[V] (AdequateStep φ C) := by
    let _ := (adequateStep_defines (V := V) φ).to_definable
    exact DefinableRel₃.comp (P := AdequateStep φ) (DefinableFunction.const C) (DefinableFunction.projection 0) (DefinableFunction.projection 1)
  obtain ⟨F,defF,choose⟩ := definable_ordinal_selector (AdequateStep φ C) defStep
  have advance (b : V) (hb : b ∈ θ) (nz : b ≠ ∅) : F b ∈ θ ∧ F b ≠ ∅ ∧ LeastStep φ C b (F b) := by
    obtain ⟨y,hy,ok⟩ := supply b hb nz
    obtain ⟨ofb,selected,least⟩ := (choose b).resolve_right (fun miss => miss.1 ⟨y,ok.1.1,ok⟩)
    have bounded : ofb.toOrdinal < ord.toOrdinal := lt_of_le_of_lt (least y ok.1.1 ok) (show ok.1.1.toOrdinal < ord.toOrdinal from hy)
    exact ⟨bounded,fun e => not_mem_empty (e ▸ selected.1.2.1),selected,
      fun z hz o => (not_lt_of_ge (show ofb.toOrdinal ≤ o.1.1.toOrdinal from least z o.1.1 o)) hz⟩
  obtain ⟨f,defined,first,next⟩ := OpenTuring.SetTheory.Recursion.definable_iteration a F defF
  have safe : ∀ i ∈ (ω : V), f i ∈ θ ∧ f i ≠ ∅ := by
    apply naturalNumber_induction (fun i => f i ∈ θ ∧ f i ≠ ∅) (by definability)
    · rw [first]
      exact ⟨small,nonzero⟩
    · intro i hi ih
      rw [next i hi]
      exact ⟨(advance _ ih.1 ih.2).1,(advance _ ih.1 ih.2).2.1⟩
  obtain ⟨h,seq,len,reads⟩ := sequence_of_natural_function f defined
  have fn : h ∈ θ ^ (ω : V) := by
    rw [← len]
    apply seq_function_into seq
    intro y hy
    obtain ⟨i,e⟩ := mem_range_iff.mp hy
    have hi := len ▸ seq.lt_lh_of_mem e
    exact seq.znth_eq_of_mem e ▸ (reads i hi).symm ▸ (safe i hi).1
  refine ⟨h,fn,seq,len,(reads 0 zero_mem_ω).trans first,fun i hi => ?_⟩
  rw [reads i hi,reads _ (ω_succ_closed hi),next i hi]
  exact (advance _ (safe i hi).1 (safe i hi).2).2.2

/-- All stages and their least choices are fixed, while the chart
witnesses can move. Countable dependent choice bounds the *whole*
set-sized ladder strictly below Θ. -/
theorem _root_.OpenTuring.Theory.I0.Iteration.Witness.fixed_chart_ladder {height κ W X U seed : V} (w : Witness height κ W X U seed)
    (closed : OpenTuring.SetTheory.Rank.SuccClosed w.heightOrdinal.toOrdinal) (φ : Formula 2) :
    letI := class_zf X
    let Point := ConstructiblePoint X
    let C := basePoint X
    OpenTuring.SetTheory.Choice.PointedDC Point → ∀ θ a : Point, CarrierTheta C θ → a ∈ θ → a ≠ ∅ → w.classMap a = a →
      (∀ b ∈ θ, b ≠ ∅ → φ.eval (· ∈ ·) ![C,b]) →
      ∃ h : Point, ChartLadder φ C a h ∧ w.classMap h = h ∧ (∀ i ∈ (ω : Point), w.classMap (znth h i) = znth h i) ∧
        ∃ β ∈ θ, range h ⊆ β := by
  letI := class_zf X
  let Point := ConstructiblePoint X
  let C := basePoint X
  dsimp only
  intro dc θ a least small nz fixed every
  obtain ⟨h,fn,ladder⟩ := chart_ladder_exists φ C θ a least.1 small nz (fun b hb live =>
    next_chart_below_theta φ w.heightOrdinal.toOrdinal closed w.naturals_below_height w.carrier θ least b hb live (every b hb live))
  have moved := (SetTheoryMap.relation w.classMap_elementary (chartLadder_defines φ) ![C,a,h]).mp ladder
  change ChartLadder φ (w.classMap C) (w.classMap a) (w.classMap h) at moved
  rw [w.classMap_carrier,fixed] at moved
  have mapH := chartLadder_unique moved ladder
  have mapAt (i : Point) (hi : i ∈ (ω : Point)) : w.classMap (znth h i) = znth h i := by
    have eval : w.classMap (znth h i) = znth (w.classMap h) (w.classMap i) :=
      SetTheoryMap.preservesFunction w.classMap_elementary znth.defined ![h,i]
    rwa [mapH,w.classMap_fixes_naturals i hi] at eval
  have naturals : (ω : Point) ⊆ C := by
    intro i hi
    have nat := (TransitiveClass.omega_val (P := RelativeConstructible X) TransitiveClass.ContainsOmega.omega_mem) ▸ (show i.val ∈ (ω : Point).val from hi)
    exact (congrArg (fun z : V => i.val ∈ z) w.carrier).mpr (cumulativeLevel_mono (le_of_lt w.heightOrdinal.toOrdinal.lt_succ) i.val
      (w.naturals_below_height i.val nat))
  obtain ⟨square,pairs,onto⟩ := RankStage.class_carrier_square C w.heightOrdinal.toOrdinal closed w.naturals_below_height w.carrier
  exact ⟨h,ladder,mapH,mapAt,theta_bounds_lengths least (naturals _ zero_mem_ω) (naturals _ (ofNat_mem_ω 1))
    SetTheory.one_ne_zero pairs onto (Ordinal.ω (V := Point)) naturals (omega_history_choice dc) (Ordinal.ω (V := Point)) le_rfl fn⟩

end OpenTuring.Theory.I0.Iteration.InverseReflection
