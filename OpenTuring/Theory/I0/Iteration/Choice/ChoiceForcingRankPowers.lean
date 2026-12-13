module
public import OpenTuring.SetTheory.Recursion.FoundationIteration
public import OpenTuring.SetTheory.Choice.CodedOrdinalCover
public import OpenTuring.SetTheory.Choice.CoveredSuccessors
public import OpenTuring.Theory.I0.Iteration.Rank.RankCriticalOrbit

public section


open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.Theory.I0.Iteration

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

open OpenTuring.SetTheory.Coding.SetAssignments (CodedElementary PreservesSatisfaction ReadsTuple assignments mem_universe readsTuple_exists at_iff_mem_kpair kpair_is_pair)
open OpenTuring.SetTheory.Coding.FormulaWords (Tuple)
open OpenTuring.SetTheory.Graphs

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
local notation "E" => (fun x y : V => x ∈ y)

theorem plain_assignment {D f : V} (fn : f ∈ D ^ D) : f ∈ assignments D := by
  apply (mem_universe D f).mpr
  constructor
  · intro p hp t ht x hx
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_prod_iff.mp (subset_prod_of_mem_function fn p hp)
    exact ((((kpair_is_pair a b) t).mp ht).2 x hx).elim (fun eq => eq.symm ▸ ha) (fun eq => eq.symm ▸ hb)
  · intro x
    obtain ⟨y,hy,uniq⟩ := exists_unique_of_mem_function fn x.val x.property
    exact ⟨y,(at_iff_mem_kpair f x.val y).mpr hy,fun z hz => uniq z ((at_iff_mem_kpair f x.val z).mp hz)⟩

/-- Composing actual function graphs preserves internally coded
satisfaction, not only the metatheory's standard formulas. -/
theorem compose_rank_elementary {D f g : V} (ff : f ∈ D ^ D)
    (first : PreservesSatisfaction D D f) (second : PreservesSatisfaction D D g) :
    PreservesSatisfaction D D (compose f g) := by
  intro word wf i hi args tuple images reads
  obtain ⟨mid,through,bounded⟩ := readsTuple_exists (plain_assignment ff) tuple.1 tuple.2.2
  have middle : Tuple D mid _ := ⟨through.sequence,through.length.trans tuple.2.1,bounded⟩
  have last : ReadsTuple g mid images := by
    refine ⟨reads.sequence,reads.length.trans through.length.symm,fun k hk => ?_⟩
    have inArgs := through.length ▸ hk
    obtain ⟨z,hit,edge⟩ := kpair_mem_compose_iff.mp ((at_iff_mem_kpair _ _ _).mp (reads.each k inArgs))
    letI := IsFunction.of_mem ff
    have equal := IsFunction.unique hit ((at_iff_mem_kpair _ _ _).mp (through.each k inArgs))
    exact (at_iff_mem_kpair _ _ _).mpr (equal ▸ edge)
  exact (first word wf i hi args tuple mid through).trans (second word wf i hi mid middle images last)

theorem identity_preserves (D : V) : PreservesSatisfaction D D (SetTheory.identity D) := by
  intro word wf i hi args tuple images reads
  have same : images = args := by
    apply reads.sequence.lh_ext tuple.1 reads.length
    intro k a b ka kb
    have inside := tuple.1.lt_lh_of_mem kb
    have entry := (at_iff_mem_kpair _ _ _).mp (reads.each k inside)
    have eq := (kpair_mem_identity_iff.mp entry).2
    exact (reads.sequence.znth_eq_of_mem ka).symm.trans (eq.symm.trans (tuple.1.znth_eq_of_mem kb))
  rw [same]

/-- Internally finite powers of a set-coded elementary map. The graph
recursion and the induction on its elementarity take place in ZF. -/
theorem elementary_graph_powers {D g : V} (graph : g ∈ D ^ D) (preserves : PreservesSatisfaction D D g) :
    ∃ power : V → V, (ℒₛₑₜ-function₁[V] power) ∧ power 0 = SetTheory.identity D ∧
      (∀ n ∈ (ω : V), power (SetTheory.succ n) = compose (power n) g) ∧
      ∀ n ∈ (ω : V), power n ∈ D ^ D ∧ CodedElementary D (power n) := by
  have defStep : ℒₛₑₜ-function₁[V] (fun f => compose f g) := by
    have := (OpenTuring.SetTheory.Graphs.compose_defines (V := V)).to_definable
    definability
  obtain ⟨power,d,zero,step⟩ := OpenTuring.SetTheory.Recursion.definable_iteration (SetTheory.identity D) (fun f => compose f g) defStep
  refine ⟨power,d,zero,step,?_⟩
  let P (n : V) := power n ∈ D ^ D ∧ CodedElementary D (power n)
  have defined : ℒₛₑₜ-predicate[V] P := by
    have coded := (OpenTuring.SetTheory.Coding.SetAssignments.codedElementary_defines (V := V)).to_definable
    unfold P
    definability
  apply naturalNumber_induction P defined
  · change power 0 ∈ D ^ D ∧ CodedElementary D (power 0)
    rw [zero]
    exact ⟨identity_mem_function D,plain_assignment (identity_mem_function D),identity_preserves D⟩
  · intro n hn ih
    change power (SetTheory.succ n) ∈ D ^ D ∧ CodedElementary D (power (SetTheory.succ n))
    rw [step n hn]
    have fn := compose_function ih.1 graph
    exact ⟨fn,plain_assignment fn,compose_rank_elementary ih.1 ih.2.2 preserves⟩

end OpenTuring.Theory.I0.Iteration
