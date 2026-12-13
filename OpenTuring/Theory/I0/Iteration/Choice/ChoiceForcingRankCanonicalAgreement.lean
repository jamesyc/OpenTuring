module
public import OpenTuring.Theory.I0.Iteration.Choice.ChoiceForcingRankTwoStepAgreement

public section


open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Classes (TransitiveClass)
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.SetTheory.Forcing.RankForcing
open OpenTuring.Theory.I0.Iteration
open OpenTuring.SetTheory (MembershipEndEmbedding)
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Rank (cumulativeLevel)
open RankGround OpenTuring.SetTheory.RankStage OpenTuring.SetTheory.RelativeHierarchy OpenTuring.SetTheory.MembershipEndEmbedding OpenTuring.SetTheory.Graphs
attribute [local instance] OpenTuring.Theory.I0.Iteration.stageSetStructure
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private theorem rank_levy_works_iff [Countable V] {Q o one : V} (laws : Iteration.OrderLaws Q o one) (A γ δ : V) :
    (worksDef rankLevyExpr).Evalb (A :> ![Q,o,checkName one γ,checkName one δ]) ↔
      ∀ G : GroundGeneric Q (Refines o),
        letI := generic_extension_zf laws.2.1 G laws.1 laws.2.2.1 laws.2.2.2
        let f := check laws.2.1 G laws.1 one
        (genericNameModel laws.2.1 G laws.1).val A = levy (f γ) (cumulativeLevel (f δ)) := by
  let v : Fin 2 → V := ![checkName one γ,checkName one δ]
  apply (works_iff_generics laws.2.1 laws.1 rankLevyExpr v A).trans
  apply forall_congr'
  intro G
  letI := generic_extension_zf laws.2.1 G laws.1 laws.2.2.1 laws.2.2.2
  let N := genericNameModel laws.2.1 G laws.1
  let f := check laws.2.1 G laws.1 one
  have env : N.val A :> N.val ∘ v = ![N.val A,f γ,f δ] := by
    funext i
    fin_cases i <;> rfl
  change rankLevyExpr.eval (· ∈ ·) (N.val A :> N.val ∘ v) ↔ _
  rw [env]
  exact rankLevy_eval _ _ _

variable (height : Ordinal V) [Nonempty (Points height)] [(Points height)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem rank_level_value (b : Ordinal (Points height)) :
    (cumulativeLevel b.val).val = cumulativeLevel b.val.val := by
  let U (x : V) := x ∈ cumulativeLevel height.val
  letI : TransitiveClass U := ⟨fun {_ _} hx hy => (OpenTuring.SetTheory.Rank.level_transitive height).transitive _ hx _ hy,by unfold U; definability⟩
  letI : Nonempty (Subtype U) := inferInstanceAs (Nonempty (Points height))
  letI : (Subtype U)↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := inferInstanceAs ((Points height)↓[ℒₛₑₜ] ⊧* 𝗭𝗙)
  let out := ((rankInclusion height).map_ordinal b.val b.ordinal).toOrdinal
  have small : out < height := (OpenTuring.SetTheory.Rank.ordinal_mem_level_iff out height).mp b.val.property
  have ords (α : Ordinal V) (low : α ≤ out) : U α.val :=
    (OpenTuring.SetTheory.Rank.ordinal_mem_level_iff α height).mpr (lt_of_le_of_lt low small)
  have same : b.val = ⟨out.val,ords out le_rfl⟩ := Subtype.ext rfl
  rw [same]
  exact TransitiveClass.cumulativeLevel_val_through (P := U) out
    (OpenTuring.SetTheory.Rank.level_in_level height small) ords out le_rfl

/-- The inner witness forces the common search below the rank. The two
least ranks match, since every candidate in either smaller rank is
tested by exactly the same generics. Thus the literal name agrees. -/
theorem rank_canonical_levy_agreement [Countable V] [Countable (Points height)]
    {Q o one : Points height} (laws : Iteration.OrderLaws Q o one)
    (supply : ∀ b ∈ height.val, ∃ μ : Ordinal V, b ∈ μ.val ∧ μ < height ∧
      OpenTuring.SetTheory.Rank.SuccClosed μ ∧ RegularLength μ.val ∧ Q.val ∈ cumulativeLevel μ.val)
    (γ : Points height) (δ : Ordinal (Points height)) :
    (rankLevyName Q o one γ δ.val).val = rankLevyName Q.val o.val one.val γ.val δ.val.val := by
  let U (x : V) := x ∈ cumulativeLevel height.val
  letI : TransitiveClass U := ⟨fun {_ _} hx hy => (OpenTuring.SetTheory.Rank.level_transitive height).transitive _ hx _ hy,by unfold U; definability⟩
  letI : Nonempty (Subtype U) := inferInstanceAs (Nonempty (Points height))
  letI : (Subtype U)↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := inferInstanceAs ((Points height)↓[ℒₛₑₜ] ⊧* 𝗭𝗙)
  let e := rankInclusion height
  let big := e.map_order_laws laws
  let inner := ![Q,o,checkName one γ,checkName one δ.val]
  let outer := ![Q.val,o.val,checkName one.val γ.val,checkName one.val δ.val.val]
  let test := worksDef rankLevyExpr
  have agrees (A : Points height) : test.Evalb (A :> inner) ↔ test.Evalb (A.val :> outer) := by
    refine (rank_levy_works_iff laws A γ δ.val).trans
      (Iff.trans ?_ (rank_levy_works_iff big A.val γ.val δ.val.val).symm)
    constructor
    · intro all G
      exact (rank_levy_name_test_from_outer height laws G supply A γ δ).mp (all (e.restrictGeneric G))
    · intro all H
      let G := e.extendGeneric (rankInclusion_subsets height Q) H
      have read := rank_levy_name_test_from_outer height laws G supply A γ δ
      dsimp only at read
      have same : e.restrictGeneric G = H :=
        e.restrictGeneric_extendGeneric (rankInclusion_subsets height Q) H
      rw [same] at read
      exact read.mpr (all G)
  have start : test.Evalb (rankLevyName Q o one γ δ.val :> inner) :=
    (rank_levy_works_iff laws (rankLevyName Q o one γ δ.val) γ δ.val).mpr fun H =>
      rank_levy_name laws.2.1 laws.1 laws.2.2.1 laws.2.2.2 γ δ.val H
  obtain ⟨i,ii,il,ir⟩ := canonicalName_witness test inner ⟨_,start⟩
  obtain ⟨j,ji,jl,jr⟩ := canonicalName_witness test outer ⟨_,(agrees _).mp start⟩
  let raw := (e.map_ordinal _ i.ordinal).toOrdinal
  have ilow : raw < height := (OpenTuring.SetTheory.Rank.ordinal_mem_level_iff raw height).mp i.val.property
  have first : j ≤ raw := le_of_not_gt fun lt => by
    obtain ⟨A,ha,w⟩ := ii
    have old : A.val ∈ (cumulativeLevel i.val).val := ha
    exact jl raw.val lt ⟨A.val,(congrArg (fun R : V => A.val ∈ R) (rank_level_value height i)).mp old,
      (agrees A).mp w⟩
  have second : raw ≤ j := le_of_not_gt fun lt => by
    let p : Points height := ⟨j.val,OpenTuring.SetTheory.Rank.ordinal_subset_level height _ (lt_trans lt ilow)⟩
    let q := ((TransitiveClass.ordinal_iff (P := U) p).mpr j.ordinal).toOrdinal
    obtain ⟨A,ha,w⟩ := ji
    have lev : (cumulativeLevel q.val).val = cumulativeLevel j.val := rank_level_value height q
    have full : A ∈ (cumulativeLevel q.val).val := (congrArg (fun R : V => A ∈ R) lev).mpr ha
    let a : Points height := ⟨A,(OpenTuring.SetTheory.Rank.level_transitive height).transitive _ (cumulativeLevel q.val).property _ full⟩
    exact il p (Ordinal.lt_def.mp lt) ⟨a,full,(agrees a).mpr w⟩
  have levels : (cumulativeLevel i.val).val = cumulativeLevel j.val :=
    (rank_level_value height i).trans (congrArg cumulativeLevel (congrArg Ordinal.val (le_antisymm second first)))
  rw [rankLevyName_isCanonical,rankLevyName_isCanonical]
  apply mem_ext_iff.mpr
  intro y
  constructor
  · intro found
    let y' : Points height := ⟨y,(OpenTuring.SetTheory.Rank.level_transitive height).transitive _ (canonicalName test inner).property _ found⟩
    obtain ⟨a,ha,w,hit⟩ := (ir y').mp found
    have here : a.val ∈ (cumulativeLevel i.val).val := ha
    exact (jr y).mpr ⟨a.val,(congrArg (fun R : V => a.val ∈ R) levels).mp here,(agrees a).mp w,hit⟩
  · intro found
    obtain ⟨a,ha,w,hit⟩ := (jr y).mp found
    have atI : a ∈ (cumulativeLevel i.val).val := levels.symm ▸ ha
    let A : Points height := ⟨a,(OpenTuring.SetTheory.Rank.level_transitive height).transitive _ (cumulativeLevel i.val).property _ atI⟩
    let y' : Points height := ⟨y,(OpenTuring.SetTheory.Rank.level_transitive height).transitive _ A.property _ hit⟩
    exact (ir y').mpr ⟨A,atI,(agrees A).mpr w,hit⟩

end OpenTuring.SetTheory.Forcing.RankForcing
