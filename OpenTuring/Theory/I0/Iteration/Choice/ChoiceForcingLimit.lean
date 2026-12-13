module
public import OpenTuring.Theory.I0.Iteration.Choice.ChoiceForcingCofinal
public import OpenTuring.SetTheory.Choice.CodedOrdinalCover
public import OpenTuring.SetTheory.Choice.CoveredSuccessors

public section

open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory.Graphs (function_value_entry)

open OpenTuring.SetTheory OpenTuring.SetTheory.Choice
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.SetTheory.OrdinalChoice

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Choice OpenTuring.SetTheory.Graphs
open OpenTuring.SetTheory.Coding.SetAssignments (at_iff_mem_kpair)

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private theorem clock_is_identity (time : V → V) (defined : ℒₛₑₜ-function₁[V] time)
    (zero : time 0 = 0) (next : ∀ n ∈ (ω : V), time (SetTheory.succ n) = SetTheory.succ (time n)) :
    ∀ n ∈ (ω : V), time n = n := by
  apply naturalNumber_induction (fun n => time n = n) (by definability) zero
  intro n hn ih
  exact (next n hn).trans (congrArg SetTheory.succ ih)

private theorem chain_monotone (part : V → V) (defined : ℒₛₑₜ-function₁[V] part)
    (grows : ∀ n ∈ (ω : V), part n ⊆ part (SetTheory.succ n)) {i j : V}
    (hi : i ∈ (ω : V)) (hj : j ∈ (ω : V)) (le : i ⊆ j) : part i ⊆ part j := by
  have all : ∀ j ∈ (ω : V), i ⊆ j → part i ⊆ part j := by
    apply naturalNumber_induction (fun j => i ⊆ j → part i ⊆ part j) (by definability)
    · intro h
      have eq : i = (0 : V) := subset_empty_iff_eq_empty.mp h
      exact eq ▸ subset_refl _
    · intro n hn ih small
      let α := (IsOrdinal.nat hi).toOrdinal
      let β := (IsOrdinal.nat hn).toOrdinal
      rcases eq_or_lt_of_le (show α ≤ β.succ from small) with eq | lt
      · rw [show i = SetTheory.succ n from congrArg Ordinal.val eq]
      · rcases mem_succ_iff.mp (show i ∈ SetTheory.succ n from lt) with eq | before
        · exact eq ▸ (grows n hn)
        · exact subset_trans (ih ((IsOrdinal.nat hn).toIsTransitive.transitive i before)) (grows n hn)
  exact all j hj le

/-- At a height of countable cofinality, pointed DC joins the compatible
branches supplied by dependent choice at cofinally many shorter heights. -/
theorem history_choice_of_cofinal (height : Ordinal V) (cut : V → V)
    (defined : ℒₛₑₜ-function₁[V] cut) (dc : PointedDC V)
    (ordered : ∀ n ∈ (ω : V), IsOrdinal (cut n))
    (bounded : ∀ n ∈ (ω : V), cut n ⊆ (height : V))
    (increasing : ∀ n ∈ (ω : V), cut n ⊆ cut (SetTheory.succ n))
    (cofinal : ∀ i ∈ (height : V), ∃ n ∈ (ω : V), i ∈ cut n)
    (choice : ∀ n ∈ (ω : V), HistoryChoice (cut n)) : HistoryChoice (height : V) := by
  intro Y r inhabited total
  have serial (i : V) (hi : i ∈ (height : V)) (f : V) (fn : f ∈ Y ^ i) :
      ∃ y ∈ Y, (⟨f,y⟩ₖ : V) ∈ r := by
    obtain ⟨y,hy,hit⟩ := total i hi f fn
    exact ⟨y,hy,(at_iff_mem_kpair _ _ _).mp hit⟩
  let X := ℘ ((height : V) ×ˢ Y)
  let P (p : V) := LegalBranch Y r (cut (kpair.π₁ p)) (kpair.π₂ p)
  have defP : ℒₛₑₜ-predicate[V] P := by
    have := legalBranch_definable Y r
    unfold P
    definability
  let Z := sep ((ω : V) ×ˢ X) P defP
  have typed {n f : V} (hn : n ∈ (ω : V)) (hf : LegalBranch Y r (cut n) f) :
      (⟨n,f⟩ₖ : V) ∈ Z := by
    have small : f ∈ X := mem_power_iff.mpr fun p hp => by
      obtain ⟨i,hi,y,hy,rfl⟩ := mem_prod_iff.mp (subset_prod_of_mem_function hf.1 p hp)
      exact mem_prod_iff.mpr ⟨i,bounded n hn i hi,y,hy,rfl⟩
    exact mem_sep_iff.mpr ⟨mem_prod_iff.mpr ⟨n,hn,f,small,rfl⟩,by
      simpa only [P,kpair.π₁_kpair,kpair.π₂_kpair] using hf⟩
  have unpack {p : V} (hp : p ∈ Z) :
      kpair.π₁ p ∈ (ω : V) ∧ LegalBranch Y r (cut (kpair.π₁ p)) (kpair.π₂ p) := by
    obtain ⟨prod,rule⟩ := mem_sep_iff.mp hp
    obtain ⟨n,hn,f,_,rfl⟩ := mem_prod_iff.mp prod
    exact ⟨by simpa only [kpair.π₁_kpair] using hn,rule⟩
  let step (p q : V) := kpair.π₁ q = SetTheory.succ (kpair.π₁ p) ∧ kpair.π₂ p ⊆ kpair.π₂ q
  have defStep : ℒₛₑₜ-relation[V] step := by unfold step; definability
  let R := boundedRelationGraph Z Z step defStep
  have next (p : V) (hp : p ∈ Z) : ∃ q ∈ Z, (⟨p,q⟩ₖ : V) ∈ R := by
    let n := kpair.π₁ p
    obtain ⟨hn,branch⟩ := unpack hp
    have hs := ω_succ_closed hn
    obtain ⟨g,hg,eq⟩ := extend_legal_branch (short := (ordered n hn).toOrdinal)
      (long := (ordered _ hs).toOrdinal) (increasing n hn) (choice _ hs Y) inhabited
      (fun i hi => serial i (bounded _ hs i hi)) branch
    have inside := typed hs hg
    refine ⟨_,inside,boundedRelationGraph_reads.mpr ⟨hp,inside,?_⟩⟩
    change kpair.π₁ (⟨SetTheory.succ n,g⟩ₖ : V) = _ ∧ _ ⊆ kpair.π₂ (⟨SetTheory.succ n,g⟩ₖ : V)
    simp only [kpair.π₁_kpair,kpair.π₂_kpair]
    exact ⟨rfl,eq ▸ restrict_subset g (cut n)⟩
  obtain ⟨p,pf,initial⟩ := choice 0 zero_mem_ω Y r inhabited fun i hi =>
    total i (bounded 0 zero_mem_ω i hi)
  have pLegal : LegalBranch Y r (cut 0) p := ⟨pf,fun i hi y hit =>
    (at_iff_mem_kpair _ _ _).mp (initial i hi y ((at_iff_mem_kpair _ _ _).mpr hit))⟩
  obtain ⟨s,sf,start,advance⟩ := dc R Z (⟨(0 : V),p⟩ₖ : V)
    (fun _ h => (mem_boundedRelationGraph.mp h).1) (typed zero_mem_ω pLegal) next
  letI := IsFunction.of_mem sf
  let time (n : V) := kpair.π₁ (value s n)
  let part (n : V) := kpair.π₂ (value s n)
  have dt : ℒₛₑₜ-function₁[V] time := by unfold time; definability
  have dp : ℒₛₑₜ-function₁[V] part := by unfold part; definability
  have grows (n : V) (hn : n ∈ (ω : V)) :
      time (SetTheory.succ n) = SetTheory.succ (time n) ∧ part n ⊆ part (SetTheory.succ n) :=
    (boundedRelationGraph_reads.mp (advance n hn _ _ (function_value_entry sf hn)
      (function_value_entry sf (ω_succ_closed hn)))).2.2
  have clock := clock_is_identity time dt (by simp only [time,value_of_entry start,kpair.π₁_kpair])
    (fun n hn => (grows n hn).1)
  have parts (n : V) (hn : n ∈ (ω : V)) : LegalBranch Y r (cut n) (part n) := by
    have h : LegalBranch Y r (cut (time n)) (part n) := (unpack (mem_of_mem_functions sf (function_value_entry sf hn)).2).2
    rwa [clock n hn] at h
  let F := repl part dp (ω : V)
  have unionBranch : LegalBranch Y r (height : V) (⋃ˢ F) := by
    apply union_legal_branches height
    · intro f hf
      obtain ⟨n,hn,rfl⟩ := (repl_spec dp).mp hf
      have branch := parts n hn
      rw [domain_eq_of_mem_function branch.1]
      exact ⟨ordered n hn,bounded n hn,branch⟩
    · intro f hf g hg
      obtain ⟨n,hn,rfl⟩ := (repl_spec dp).mp hf
      obtain ⟨m,hm,rfl⟩ := (repl_spec dp).mp hg
      rcases le_total (IsOrdinal.nat hn).toOrdinal (IsOrdinal.nat hm).toOrdinal with le | le
      · exact ⟨_,hg,chain_monotone part dp (fun k hk => (grows k hk).2) hn hm le,subset_refl _⟩
      · exact ⟨_,hf,subset_refl _,chain_monotone part dp (fun k hk => (grows k hk).2) hm hn le⟩
    · intro i hi
      obtain ⟨n,hn,found⟩ := cofinal i hi
      exact ⟨_,(repl_spec dp).mpr ⟨n,hn,rfl⟩,(domain_eq_of_mem_function (parts n hn).1).symm ▸ found⟩
  exact ⟨_,unionBranch.1,fun i hi y hit => (at_iff_mem_kpair _ _ _).mpr
    (unionBranch.2 i hi y ((at_iff_mem_kpair _ _ _).mp hit))⟩

end OpenTuring.SetTheory.OrdinalChoice
