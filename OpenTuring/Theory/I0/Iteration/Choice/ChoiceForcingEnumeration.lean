module
public import OpenTuring.SetTheory.Choice.CodedOrdinalCover
public import OpenTuring.SetTheory.Choice.CoveredSuccessors
public import OpenTuring.SetTheory.Classes.Coded.MapOperations
public import OpenTuring.SetTheory.Coding.CodedElementarity
public import OpenTuring.SetTheory.Rank.FoundationCollection
public import OpenTuring.SetTheory.Coding.FoundationOperations
public import OpenTuring.SetTheory.Classes.RelativeConstructibleSemantics
public import OpenTuring.SetTheory.Choice.OrdinalHistories

public section

open OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.SetTheory.OrdinalChoice
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Coding.SetAssignments (at_iff_mem_kpair)
open OpenTuring.SetTheory.Graphs

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- With history choice at κ, a set admitting no injection from κ
already has a surjective ordinal enumeration strictly below κ. -/
theorem enumerate_before_of_no_injection (κ : Ordinal V) {Y : V} (inhabited : IsNonempty Y)
    (dc : HistoryChoiceOn (κ : V) Y) (no : ¬∃ g ∈ Y ^ (κ : V), Injective g) :
    ∃ α : Ordinal V, α < κ ∧ ∃ f ∈ Y ^ (α : V), range f = Y := by
  obtain ⟨a,ha⟩ := inhabited.nonempty
  let fresh (past y : V) := range past ≠ Y → y ∉ range past
  have defF : ℒₛₑₜ-relation[V] fresh := by unfold fresh; definability
  let R := boundedRelationGraph (historySpace (κ : V) Y) Y fresh defF
  obtain ⟨g,fn,used⟩ := dc R ⟨a,ha⟩ (fun i hi f fp => by
    have take (y : V) (hy : y ∈ Y) (ok : fresh f y) :=
      (at_iff_mem_kpair R f y).mpr (boundedRelationGraph_reads.mpr
        ⟨mem_historySpace.mpr ⟨i,hi,fp⟩,hy,ok⟩)
    by_cases exhausted : range f = Y
    · exact ⟨a,ha,take a ha (fun h => (h exhausted).elim)⟩
    · have other : ∃ y ∈ Y, y ∉ range f := by
        by_contra! all
        exact exhausted (subset_antisymm (range_subset_of_mem_function fp) all)
      obtain ⟨y,hy,miss⟩ := other
      exact ⟨y,hy,take y hy (fun _ => miss)⟩)
  letI := IsFunction.of_mem fn
  by_contra missing
  have unused {i y : V} (hi : i ∈ (κ : V)) (hit : (⟨i,y⟩ₖ : V) ∈ g) : y ∉ range (g ↾ i) := by
    apply (boundedRelationGraph_reads.mp ((at_iff_mem_kpair _ _ _).mp
      (used i hi y ((at_iff_mem_kpair _ _ _).mpr hit)))).2.2
    intro all
    let α := (κ.ordinal.of_mem hi).toOrdinal
    have valid := IsFunction.mem_function (g ↾ i)
    rw [all,domain_restrict_eq,domain_eq_of_mem_function fn,inter_eq_right_of_subset (κ.ordinal.toIsTransitive.transitive i hi)] at valid
    exact missing ⟨α,hi,g ↾ i,valid,all⟩
  apply no
  refine ⟨g,fn,fun i j y left right => ?_⟩
  have hi := (mem_of_mem_functions fn left).1
  have hj := (mem_of_mem_functions fn right).1
  rcases lt_trichotomy (κ.ordinal.of_mem hi).toOrdinal (κ.ordinal.of_mem hj).toOrdinal with lt | eq | gt
  · exact (unused hj right (mem_range_of_kpair_mem (kpair_mem_restrict_iff.mpr ⟨left,lt⟩))).elim
  · exact congrArg Ordinal.val eq
  · exact (unused hi left (mem_range_of_kpair_mem (kpair_mem_restrict_iff.mpr ⟨right,gt⟩))).elim

/-- A moved critical ordinal cannot inject into a fixed set whose
elements are fixed pointwise. The image of such an injection would
repeat an old value at the critical ordinal. -/
theorem no_injection_into_pointwise_fixed {j : V → V} (elementary : OpenTuring.FirstOrder.MembershipFragment.Elementary (· ∈ ·) j)
    {κ Y : V} (moves : κ ∈ j κ) (below : ∀ i ∈ κ, j i = i)
    (stays : j Y = Y) (fixed : ∀ y ∈ Y, j y = y) :
    ¬∃ f ∈ Y ^ κ, Injective f := by
  rintro ⟨f,fn,inj⟩
  have image : j f ∈ j Y ^ j κ := (SetTheoryMap.relation elementary OpenTuring.SetTheory.Graphs.functionGraph_defines ![f,Y,κ]).mp fn
  have embeds : Injective (j f) := (SetTheoryMap.relation elementary Injective.defined ![f]).mp inj
  obtain ⟨y,hy,hit⟩ := exists_of_mem_function image κ moves
  have same := fixed y (stays ▸ hy)
  have mappedRange : j (range f) = range (j f) := SetTheoryMap.preservesFunction elementary range.defined ![f]
  have present : j y ∈ j (range f) := by rw [same,mappedRange]; exact mem_range_of_kpair_mem hit
  obtain ⟨i,entry⟩ := mem_range_iff.mp ((elementary.mem_iff y (range f)).mpr present)
  have hi := (mem_of_mem_functions fn entry).1
  have old : OpenTuring.SetTheory.Coding.AssignmentCode.At (fun a b : V => a ∈ b) f i y := (at_iff_mem_kpair _ _ _).mpr entry
  have new := (SetTheoryMap.relation elementary OpenTuring.SetTheory.Coding.SetAssignments.at_defines ![f,i,y]).mp old
  have atI := (at_iff_mem_kpair (j f) (j i) (j y)).mp new
  rw [below i hi,same] at atI
  exact mem_irrefl κ ((embeds i κ y atI hit) ▸ hi)

end OpenTuring.SetTheory.OrdinalChoice
