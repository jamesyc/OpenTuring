module
public import OpenTuring.SetTheory.Forcing.CheckEmbedding
public import OpenTuring.Theory.I0.Iteration.Forcing.Rank.GenericSubsetAgreement
public import OpenTuring.Theory.I0.Iteration.Forcing.Rank.NameLedger

public section


open OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory
namespace OpenTuring.SetTheory.Forcing.RankForcing
open OpenTuring.Theory.I0.Iteration
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Coding.AssignmentCode (Domain)
open OpenTuring.FirstOrder.MembershipFragment (Formula)
open OpenTuring.SetTheory.Coding.SetElementarity (domainMem)
open OpenTuring.SetTheory.Rank (cumulativeLevel cumulativeLevel_defines cumulativeLevel_mono mem_cumulativeLevel)
open InverseReflection OpenTuring.FirstOrder.MembershipFragment RankGround
attribute [local instance] OpenTuring.Theory.I0.Iteration.stageSetStructure
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

def badTableFormula : Formula 4 := (lower solvesTableDef id Empty.elim).negation

/-- A transitive pool containing the four named arguments suffices for
bad-table forcing. The table test is bounded in the resulting values. -/
theorem bad_table_pool_truth {Q o one S : V} (laws : Iteration.OrderLaws Q o one)
    (G : GroundGeneric Q (Refines o)) (tr : IsTransitive S)
    (v : Fin 4 → Domain (fun x y : V => x ∈ y) S) :
    letI := generic_extension_zf laws.2.1 G laws.1 laws.2.2.1 laws.2.2.2
    let N := genericNameModel laws.2.1 G laws.1
    ¬SolvesTable (N.val (v 0).val) (N.val (v 1).val) (N.val (v 2).val) (N.val (v 3).val) ↔
      ∃ p, G.holds p ∧ Holds S Q o p badTableFormula (Subtype.val ∘ v) := by
  letI := generic_extension_zf laws.2.1 G laws.1 laws.2.2.1 laws.2.2.2
  let N := genericNameModel laws.2.1 G laws.1
  let T := N.val (S ×ˢ Q)
  let w := poolValue laws.2.1 G laws.1 ∘ v
  have quoted : (lower solvesTableDef id Empty.elim).eval (domainMem T) w ↔ solvesTableDef.Evalb w := by
    have h := lower_eval solvesTableDef id Empty.elim w
    simpa only [Function.comp_id,Empty.eq_elim,Semiformula.Evalb.eq_1,OpenTuring.Theory.I0.Iteration.stage_mem] using h
  have actual := bounded_set_absolute (pool_transitive tr laws.2.1 G laws.1) solvesTable_bounded w
  have names : Subtype.val ∘ w = ![N.val (v 0).val,N.val (v 1).val,N.val (v 2).val,N.val (v 3).val] := by
    funext i; fin_cases i <;> rfl
  rw [names] at actual
  have semantics := quoted.trans (actual.trans (solvesTable_defines.iff _))
  exact (semantics.not.symm.trans (Formula.eval_negation _ _ _).symm).trans
    (pool_truth tr laws.2.1 G laws.1 badTableFormula v)

theorem lower_rank_name_bounds {Q : V} (h : Ordinal V) (closed : OpenTuring.SetTheory.Rank.SuccClosed h)
    (supply : ∀ b ∈ h.val, ∃ μ : Ordinal V, b ∈ μ.val ∧ μ < h ∧
      OpenTuring.SetTheory.Rank.SuccClosed μ ∧ RegularLength μ.val ∧ Q ∈ cumulativeLevel μ.val) :
    ∀ β ∈ h.succ.val, rankNames Q β ⊆ cumulativeLevel h.val := by
  have strict (β : V) (hb : β ∈ h.val) : rankNames Q β ⊆ cumulativeLevel h.val := by
    obtain ⟨μ,bμ,μh,cl,reg,q⟩ := supply β hb
    let b := (h.ordinal.of_mem hb).toOrdinal
    have fit := rankNames_small μ cl reg q b bμ
    exact subset_trans ((OpenTuring.SetTheory.Rank.level_transitive μ).transitive _ fit) (cumulativeLevel_mono μh.le)
  intro β hb
  rcases mem_succ_iff.mp hb with eq | small
  · subst β
    intro x hx
    obtain ⟨b,hb,sub⟩ := (mem_rankNames h).mp hx
    let a := (h.ordinal.of_mem hb).toOrdinal
    exact strict a.succ.val (closed a hb) x ((mem_rankNames a.succ).mpr ⟨b,mem_succ_self _,sub⟩)
  · exact strict β small

/-- The two rank names computed from a correct ledger denote the full
lower rank and its power set in every generic extension. -/
theorem bad_table_ledger_sound {Q o one h f S R r γ : V} (laws : Iteration.OrderLaws Q o one)
    (G : GroundGeneric Q (Refines o)) (height : Ordinal V) (name : h = height.val)
    (closed : OpenTuring.SetTheory.Rank.SuccClosed height) (qW : Q ⊆ cumulativeLevel height.val)
    (ledger : RankNameLedger (cumulativeLevel height.val) (℘ (cumulativeLevel height.val)) Q h height.succ.val f)
    (tr : IsTransitive S) (cert : ExactTable S Q o R) {p : V} (hp : G.holds p)
    (wn : V) (wEq : wn = value f h ×ˢ Q) (cn : V) (cEq : cn = ℘ wn ×ˢ Q)
    (inside : ∀ i : Fin 4, (![wn,cn,checkName one γ,r] : Fin 4 → V) i ∈ S)
    (bad : HoldsWith S Q o R p badTableFormula ![wn,cn,checkName one γ,r]) :
    letI := generic_extension_zf laws.2.1 G laws.1 laws.2.2.1 laws.2.2.2
    let j := check laws.2.1 G laws.1 one
    let D := cumulativeLevel (j h)
    ¬SolvesTable D (℘ D) (j γ) ((genericNameModel laws.2.1 G laws.1).val r) := by
  letI := generic_extension_zf laws.2.1 G laws.1 laws.2.2.1 laws.2.2.2
  let N := genericNameModel laws.2.1 G laws.1
  let j := check laws.2.1 G laws.1 one
  have read : value f h = rankNames Q height.val := by
    subst h
    exact rankNameLedger_correct height rfl (OpenTuring.SetTheory.Rank.level_transitive height) qW
      (fun x hx y hy => RelativeHierarchy.pair_at_limit height closed hx hy) ledger _ height.lt_succ
  have wValue : N.val wn = cumulativeLevel (j h) := by
    rw [wEq,read,name]
    exact rankNames_value laws.2.1 G laws.1 laws.2.2.1 laws.2.2.2 height
  have cValue : N.val cn = ℘ (cumulativeLevel (j h)) := by
    rw [cEq,wEq,N.full_power_name,← wEq,wValue]
  let args : Fin 4 → Domain (fun x y : V => x ∈ y) S :=
    fun i => ⟨(![wn,cn,checkName one γ,r] : Fin 4 → V) i,inside i⟩
  have actual := (bad_table_pool_truth laws G tr args).mpr
    ⟨p,hp,(holdsWith_iff tr cert badTableFormula _ inside (G.condition _ hp)).mp bad⟩
  change ¬SolvesTable (N.val wn) (N.val cn) (N.val (checkName one γ)) (N.val r) at actual
  have valCheck : N.val (checkName one γ) = j γ := rfl
  simpa only [wValue,cValue,valCheck] using actual

/-- Checked names are in the rank-indexed pool at every rank containing
the named set. This supplies a small fixed name for the choice length. -/
theorem check_in_rankNames {Q one : V} (top : one ∈ Q) :
    ∀ a : Ordinal V, ∀ x ∈ cumulativeLevel a.val, checkName one x ∈ rankNames Q a.val := by
  let P (a : V) := ∀ x ∈ cumulativeLevel a, checkName one x ∈ rankNames Q a
  have d : ℒₛₑₜ-predicate[V] P := by
    letI := (cumulativeLevel_defines (V := V)).to_definable
    letI := rankNames_defined Q
    letI := checkName_definable one
    unfold P
    definability
  apply transfinite_induction P d
  intro a prior x hx
  obtain ⟨b,hb,sub⟩ := (mem_cumulativeLevel a).mp hx
  let β := (a.ordinal.of_mem hb).toOrdinal
  refine (mem_rankNames a).mpr ⟨b,hb,fun z hz => ?_⟩
  obtain ⟨y,hy,rfl⟩ := (checkName_entries one x z).mp hz
  exact mem_prod_iff.mpr ⟨_,prior β hb y (sub y hy),one,top,rfl⟩

end OpenTuring.SetTheory.Forcing.RankForcing
