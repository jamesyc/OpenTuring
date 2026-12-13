module
public import OpenTuring.Theory.I0.Iteration.Choice.ChoiceForcingRankNameCoverage
public import OpenTuring.Theory.I0.Iteration.Forcing.Rank.ExactTable
public import OpenTuring.Theory.I0.Iteration.Forcing.Rank.RankGraphTransfer

@[expose] public section

open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory.Graphs (function_value_entry)
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.SetTheory.Forcing.RankForcing
open OpenTuring.Theory.I0.Iteration
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory

open InverseReflection (edgeDef edge_defines pairDef pair_defines ball_bound bex_bound imp_bound edge_bounded pair_bounded)
open OpenTuring.SetTheory.Graphs
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

def RankNameLedger (W C Q h l f : V) : Prop :=
  f ∈ C ^ l ∧
    (∀ β ∈ h, ∀ B ∈ C, (⟨β,B⟩ₖ : V) ∈ f → B ⊆ W) ∧
    ∀ α ∈ l, ∀ A ∈ C, (⟨α,A⟩ₖ : V) ∈ f → ∀ z ∈ C,
      z ∈ A ↔ ∃ β ∈ α, ∃ B ∈ C, (⟨β,B⟩ₖ : V) ∈ f ∧ z ⊆ B ×ˢ Q

def rankNameLedgerDef : SetTheorySemisentence 6 :=
  “W C Q h l f. !functionDef f l C ∧ (∀ b ∈ h, ∀ B ∈ C, !edgeDef f b B → ∀ x ∈ B, x ∈ W) ∧
    ∀ a ∈ l, ∀ A ∈ C, !edgeDef f a A → ∀ z ∈ C,
      z ∈ A ↔ ∃ b ∈ a, ∃ B ∈ C, !edgeDef f b B ∧
        ∀ e ∈ z, ∃ x ∈ B, ∃ q ∈ Q, !pairDef e x q”

theorem rankNameLedger_eval (W C Q h l f : V) :
    rankNameLedgerDef.Evalb ![W,C,Q,h,l,f] ↔ RankNameLedger W C Q h l f := by
  simp [rankNameLedgerDef,RankNameLedger,function_defines.iff,edge_defines.iff,pair_defines.iff,
    mem_prod_iff,subset_def,Matrix.comp_vecCons',Function.comp_def,Matrix.vec_single_eq_const]

theorem rankNameLedger_bounded : ℬ[∈, ℒₛₑₜ].Closure rankNameLedgerDef := by
  have f := function_bounded
  have e := edge_bounded
  have p := pair_bounded
  unfold rankNameLedgerDef
  repeat' first | assumption | (solve | apply Bounding.Closure.rew; assumption) | apply ball_bound | apply bex_bound |
    apply imp_bound | apply Bounding.Closure.and | apply Bounding.Closure.or | apply Bounding.Closure.rew |
    exact Bounding.Closure.rel _ _

theorem rankNameLedger_exists (W Q : V) (h : Ordinal V) (small : ∀ β ∈ h.val, rankNames Q β ⊆ W)
    (atTop : rankNames Q h.val ⊆ W) :
    ∃ f, RankNameLedger W (℘ W) Q h.val h.succ.val f := by
  have all (a : V) (ha : a ∈ h.succ.val) : rankNames Q a ∈ ℘ W := by
    rcases mem_succ_iff.mp ha with rfl | h
    · exact mem_power_iff.mpr atTop
    · exact mem_power_iff.mpr (small _ h)
  let d := rankNames_defined Q
  let f := functionGraphOver h.succ.val (rankNames Q) d
  have fn := functionGraphOver_function h.succ.val (℘ W) (rankNames Q) d all
  have read (n z : V) : (⟨n,z⟩ₖ : V) ∈ f ↔ n ∈ h.succ.val ∧ z = rankNames Q n :=
    functionGraphOver_apply _ _ d n z
  refine ⟨f,fn,?_ ,?_⟩
  · intro b hb B hB hit
    rw [(read b B).mp hit |>.2]
    exact small b hb
  · intro a ha A hA hit z hz
    have name := (read a A).mp hit |>.2
    have mem : z ∈ rankNames Q a ↔ ∃ b ∈ a, z ⊆ rankNames Q b ×ˢ Q :=
      mem_rankNames (h.succ.ordinal.of_mem ha).toOrdinal
    rw [name,mem]
    constructor
    · rintro ⟨b,hb,sub⟩
      have hb' := h.succ.ordinal.toIsTransitive.transitive _ ha _ hb
      exact ⟨b,hb,_,all b hb',(read _ _).mpr ⟨hb',rfl⟩,sub⟩
    · rintro ⟨b,hb,B,hB,rec,sub⟩
      exact ⟨b,hb,((read b B).mp rec).2 ▸ sub⟩

/-- A checked ledger is exact even in the ambient model. Every subset
quantified over by one recursion step is already in the carrier. -/
theorem rankNameLedger_correct {W C Q f : V} (h : Ordinal V) (power : C = ℘ W) (tr : IsTransitive W)
    (qW : Q ⊆ W) (pair : ∀ x ∈ W, ∀ y ∈ W, (⟨x,y⟩ₖ : V) ∈ W)
    (ledger : RankNameLedger W C Q h.val h.succ.val f) :
    ∀ a ∈ h.succ.val, value f a = rankNames Q a := by
  let P (a : V) := a ∈ h.succ.val → value f a = rankNames Q a
  have d : ℒₛₑₜ-predicate[V] P := by have := rankNames_defined Q; unfold P; definability
  have all : ∀ α : Ordinal V, P α.val := by
    apply transfinite_induction P d
    intro a smaller ha
    have entry := function_value_entry ledger.1 ha
    have valC := (mem_of_mem_functions ledger.1 entry).2
    have bound : value f a.val ⊆ W := mem_power_iff.mp (power ▸ valC)
    apply mem_ext_iff.mpr
    intro z
    rw [mem_rankNames a]
    constructor
    · intro hz
      have zC : z ∈ C := power.symm ▸ mem_power_iff.mpr (tr.transitive _ (bound _ hz))
      obtain ⟨b,hb,B,hB,hit,sub⟩ := (ledger.2.2 _ ha _ valC entry z zC).mp hz
      let β := (a.ordinal.of_mem hb).toOrdinal
      have bH : b ∈ h.succ.val := h.succ.ordinal.toIsTransitive.transitive _ ha b hb
      letI := IsFunction.of_mem ledger.1
      have atB : B = rankNames Q b := (value_of_entry hit).symm.trans (smaller β hb bH)
      exact ⟨b,hb,atB ▸ sub⟩
    · rintro ⟨b,hb,sub⟩
      let β := (a.ordinal.of_mem hb).toOrdinal
      have bH : b ∈ h.val := by
        rcases mem_succ_iff.mp ha with eq | ha'
        · exact eq ▸ hb
        · exact h.ordinal.toIsTransitive.transitive _ ha' b hb
      have reach : b ∈ h.succ.val := mem_succ_iff.mpr (.inr bH)
      have e := function_value_entry ledger.1 reach
      have bc := (mem_of_mem_functions ledger.1 e).2
      have lower := ledger.2.1 b bH _ bc e
      have bounded : z ⊆ value f b ×ˢ Q := (smaller β hb reach).symm ▸ sub
      have zC : z ∈ C := power.symm ▸ mem_power_iff.mpr (fun p hp => by
        obtain ⟨x,hx,y,hy,rfl⟩ := mem_prod_iff.mp (bounded _ hp)
        exact pair x (lower _ hx) y (qW _ hy))
      exact (ledger.2.2 _ ha _ valC entry z zC).mpr ⟨b,hb,_,bc,e,bounded⟩
  exact fun a ha => all (h.succ.ordinal.of_mem ha).toOrdinal ha

end OpenTuring.SetTheory.Forcing.RankForcing
