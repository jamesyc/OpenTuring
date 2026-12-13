module
public import OpenTuring.SetTheory.Recursion.FoundationSequences
public import OpenTuring.SetTheory.Choice.CodedOrdinalCover
public import OpenTuring.SetTheory.Choice.CoveredSuccessors
public import OpenTuring.SetTheory.Choice.OrdinalHistories

public section


open OpenTuring.SetTheory.Recursion (seq_function_into)

open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory.Choice (OrdinalCover)
open OpenTuring.SetTheory.Graphs (function_value_entry)

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.SetTheory.OrdinalChoice
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Coding.SetAssignments (at_iff_mem_kpair)
open OpenTuring.SetTheory.Graphs

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private noncomputable def update (g labels past : V) : V :=
  value g (⟨past,value labels (domain past)⟩ₖ : V)

private theorem replay_defined (g : V) : ℒₛₑₜ-relation[V] (fun u f => IsAttempt (update g u) f) := by
  unfold IsAttempt update
  definability

private theorem prefix_fn {α β : Ordinal V} {Y f : V} (fn : f ∈ Y ^ (α : V)) (le : β ≤ α) :
    (f ↾ (β : V)) ∈ Y ^ (β : V) := by
  letI := IsFunction.of_mem fn
  have values : range (f ↾ (β : V)) ⊆ Y := by
    intro y hy
    obtain ⟨i,entry⟩ := mem_range_iff.mp hy
    exact (mem_of_mem_functions fn (kpair_mem_restrict_iff.mp entry).1).2
  have sub := mem_function_of_mem_function_of_subset (IsFunction.mem_function (f ↾ (β : V))) values
  simpa only [domain_restrict_eq,domain_eq_of_mem_function fn,inter_eq_right_of_subset le] using sub

/-- For every history of labels, ordinal recursion determines the
corresponding history of values, including at limit positions. -/
private theorem replay_exists {γ α : Ordinal V} {C Y g u : V}
    (graph : g ∈ Y ^ (historySpace (γ : V) Y ×ˢ C)) (le : α ≤ γ) (labels : u ∈ C ^ (α : V)) :
    ∃ f ∈ Y ^ (α : V), IsAttempt (update g u) f := by
  obtain ⟨f,run,len⟩ := Replacement.attempt_function_exists (update g u) (by unfold update; definability) α
  let P (i : V) := i ∈ (α : V) → ∀ y, (⟨i,y⟩ₖ : V) ∈ f → y ∈ Y
  have all : ∀ i : Ordinal V, P (i : V) := by
    apply transfinite_induction P (by unfold P; definability)
    intro i earlier hi y hit
    have small : i.val ⊆ lh f := len.symm ▸ α.ordinal.toIsTransitive.transitive _ hi
    have good : range (f ↾ (i : V)) ⊆ Y := by
      intro z hz
      obtain ⟨k,eq⟩ := mem_range_iff.mp hz
      obtain ⟨old,ki⟩ := kpair_mem_restrict_iff.mp eq
      exact earlier (i.ordinal.of_mem ki).toOrdinal ki (α.ordinal.toIsTransitive.transitive _ hi k ki) z old
    have prior : (f ↾ (i : V)) ∈ Y ^ (i : V) := by
      simpa only [run.1.lh_restrict small] using seq_function_into (run.1.restrict small) good
    have position := domain_eq_of_mem_function prior
    have code := (mem_of_mem_functions labels (function_value_entry labels hi)).2
    have arg : (⟨f ↾ (i : V),value u (i : V)⟩ₖ : V) ∈ historySpace (γ : V) Y ×ˢ C :=
      mem_prod_iff.mpr ⟨_,mem_historySpace.mpr ⟨i,le _ hi,prior⟩,_,code,rfl⟩
    have selected := (run.2 i (len.symm ▸ hi) y).mp hit
    rw [selected,update,position]
    exact (mem_of_mem_functions graph (function_value_entry graph arg)).2
  have within : range f ⊆ Y := by
    intro y hy
    obtain ⟨i,hit⟩ := mem_range_iff.mp hy
    have hi := len ▸ run.1.lt_lh_of_mem hit
    exact all (α.ordinal.of_mem hi).toOrdinal hi y hit
  exact ⟨f,len ▸ seq_function_into run.1 within,run⟩

private theorem replay_restrict {α β : Ordinal V} {C Y g u f : V} (le : β ≤ α)
    (labels : u ∈ C ^ (α : V)) (fn : f ∈ Y ^ (α : V)) (run : IsAttempt (update g u) f) :
    IsAttempt (update g (u ↾ (β : V))) (f ↾ (β : V)) := by
  have len := run.1.lh_eq_of (domain_eq_of_mem_function fn)
  have small : (β : V) ⊆ lh f := len.symm ▸ le
  letI := IsFunction.of_mem labels
  refine ⟨run.1.restrict small,fun i hi y => ?_⟩
  have inside : i ∈ (β : V) := run.1.lh_restrict small ▸ hi
  let k := (β.ordinal.of_mem inside).toOrdinal
  have sub : i ⊆ (β : V) := β.ordinal.toIsTransitive.transitive _ inside
  have localFn := prefix_fn (β := k) fn ((show k ≤ β from sub).trans le)
  have dom : domain (f ↾ i) = i := domain_eq_of_mem_function localFn
  have read : value (u ↾ (β : V)) i = value u i :=
    value_of_entry (kpair_mem_restrict_iff.mpr ⟨function_value_entry labels (le i inside),inside⟩)
  simp only [kpair_mem_restrict_iff,inside,and_true,update,restrict_restrict_of_subset sub,dom,read]
  simpa only [update,dom] using run.2 i (small i inside) y

/-- History-dependent choice on the carrier lifts to every set covered
by the carrier times an ordinal. Replay the complete decoded prefix
before using a new label, including at limit steps. -/
theorem history_choice_on_of_ordinal_cover (γ : Ordinal V) {C Y : V} (pop : IsNonempty C)
    (choice : HistoryChoiceOn (γ : V) C) (cover : OrdinalCover C Y) : HistoryChoiceOn (γ : V) Y := by
  intro r inhabited total
  let H := historySpace (γ : V) Y
  obtain ⟨a,ha⟩ := inhabited.nonempty
  have serial (past : V) (known : past ∈ H) : ∃ y ∈ Y, (⟨past,y⟩ₖ : V) ∈ r := by
    obtain ⟨i,hi,fn⟩ := mem_historySpace.mp known
    obtain ⟨y,hy,hit⟩ := total i hi past fn
    exact ⟨y,hy,(at_iff_mem_kpair _ _ _).mp hit⟩
  obtain ⟨g,graph,selects⟩ := cover.serial_labels_from ha serial
  let legal (u c : V) := ∃ f ∈ Y ^ domain u, IsAttempt (update g u) f ∧
    (⟨f,value g (⟨f,c⟩ₖ : V)⟩ₖ : V) ∈ r
  have defL : ℒₛₑₜ-relation[V] legal := by
    have space : (ℒₛₑₜ).Definable (fun e : Fin 3 → V => e 0 ∈ Y ^ domain (e 1)) := by definability
    have hit : (ℒₛₑₜ).Definable (fun e : Fin 3 → V => (⟨e 0,value g (⟨e 0,e 2⟩ₖ : V)⟩ₖ : V) ∈ r) := by definability
    exact FFL.FirstOrder.Language.Definable.exs (R := fun e f => f ∈ Y ^ domain (e 0) ∧
      IsAttempt (update g (e 0)) f ∧ (⟨f,value g (⟨f,e 1⟩ₖ : V)⟩ₖ : V) ∈ r)
      (space.and (((replay_defined g).retraction ![1,0]).and hit))
  let R := boundedRelationGraph (historySpace (γ : V) C) C legal defL
  obtain ⟨u,labels,chosen⟩ := choice R pop (fun i hi past lf => by
    let α := (γ.ordinal.of_mem hi).toOrdinal
    obtain ⟨f,fn,trace⟩ := replay_exists (α := α) graph (le_of_lt hi) lf
    obtain ⟨c,hc,_,edge⟩ := selects f (mem_historySpace.mpr ⟨i,hi,fn⟩)
    have ok : legal past c := ⟨f,(domain_eq_of_mem_function lf).symm ▸ fn,trace,edge⟩
    exact ⟨c,hc,(at_iff_mem_kpair _ _ _).mpr (boundedRelationGraph_reads.mpr
      ⟨mem_historySpace.mpr ⟨i,hi,lf⟩,hc,ok⟩)⟩)
  obtain ⟨f,fn,run⟩ := replay_exists graph le_rfl labels
  have len := run.1.lh_eq_of (domain_eq_of_mem_function fn)
  refine ⟨f,fn,fun i hi y assigned => (at_iff_mem_kpair _ _ _).mpr ?_⟩
  let α := (γ.ordinal.of_mem hi).toOrdinal
  have below : α ≤ γ := le_of_lt hi
  have prefixF := prefix_fn fn below
  have prefixU := prefix_fn labels below
  have labelEdge := function_value_entry labels hi
  obtain ⟨v,vf,attempt,accept⟩ := (boundedRelationGraph_reads.mp ((at_iff_mem_kpair _ _ _).mp
    (chosen i hi _ ((at_iff_mem_kpair _ _ _).mpr labelEdge)))).2.2
  have old := replay_restrict below labels fn run
  have vlen := attempt.1.lh_eq_of ((domain_eq_of_mem_function vf).trans (domain_eq_of_mem_function prefixU))
  have same : f ↾ i = v := IsAttempt.isAttempt_unique (α := α) old attempt
    (old.1.lh_eq_of (domain_eq_of_mem_function prefixF)) vlen
  have value := (run.2 i (len.symm ▸ hi) y).mp ((at_iff_mem_kpair _ _ _).mp assigned)
  rw [update,show domain (f ↾ i) = i from domain_eq_of_mem_function prefixF,same] at value
  simpa only [same,value] using accept

theorem history_choice_of_ordinal_covers (γ : Ordinal V) {C : V} (pop : IsNonempty C)
    (choice : HistoryChoiceOn (γ : V) C) (covers : ∀ S : V, IsNonempty S → OrdinalCover C S) :
    HistoryChoice (γ : V) := by
  intro Y r popY total
  exact history_choice_on_of_ordinal_cover γ pop choice (covers Y popY) r popY total

end OpenTuring.SetTheory.OrdinalChoice
