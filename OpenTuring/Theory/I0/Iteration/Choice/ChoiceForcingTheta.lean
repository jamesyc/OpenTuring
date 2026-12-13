module
public import OpenTuring.Theory.I0.Iteration.Ultrapower.CarrierTheta
public import OpenTuring.SetTheory.Choice.CodedOrdinalCover
public import OpenTuring.SetTheory.Choice.CoveredSuccessors
public import OpenTuring.SetTheory.Choice.OrdinalHistories

public section

open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory.Choice (compose_onto)
open OpenTuring.SetTheory.Graphs (function_value_entry)

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.SetTheory.OrdinalChoice

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Coding.SetAssignments (at_iff_mem_kpair)
open OpenTuring.Theory.I0.Iteration OpenTuring.SetTheory.Graphs

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Ordinary choice for a family indexed by α follows from α-history
choice by using only the length of the history in the successor rule. -/
theorem choose_at_indices (α : Ordinal V) {Y : V} (populated : IsNonempty Y)
    (dc : HistoryChoiceOn (α : V) Y) (R : V → V → Prop) (defined : ℒₛₑₜ-relation[V] R)
    (total : ∀ i ∈ (α : V), ∃ y ∈ Y, R i y) :
    ∃ f ∈ Y ^ (α : V), ∀ i ∈ (α : V), R i (value f i) := by
  let R' (past y : V) := R (domain past) y
  have defR : ℒₛₑₜ-relation[V] R' := by unfold R'; definability
  let r := boundedRelationGraph (historySpace (α : V) Y) Y R' defR
  obtain ⟨f,fn,law⟩ := dc r populated (fun i hi past fp => by
    obtain ⟨y,hy,hit⟩ := total i hi
    exact ⟨y,hy,(at_iff_mem_kpair _ _ _).mpr (boundedRelationGraph_reads.mpr
      ⟨mem_historySpace.mpr ⟨i,hi,fp⟩,hy,by simpa only [R',domain_eq_of_mem_function fp] using hit⟩)⟩)
  refine ⟨f,fn,fun i hi => ?_⟩
  have hit := (boundedRelationGraph_reads.mp ((at_iff_mem_kpair _ _ _).mp
    (law i hi _ ((at_iff_mem_kpair _ _ _).mpr (function_value_entry fn hi))))).2.2
  simpa only [R',domain_restrict_eq,domain_eq_of_mem_function fn,
    inter_eq_right_of_subset (α.ordinal.toIsTransitive.transitive _ hi)] using hit

/-- Forcing with conditions of length below the carrier's Θ suffices
in place of λ⁺. History choice below γ bounds every such sequence of
lengths when γ is contained in a carrier that codes pairs. -/
theorem theta_bounds_lengths {C θ a b square : V} (least : CarrierTheta C θ)
    (left : a ∈ C) (right : b ∈ C) (distinct : b ≠ a)
    (paired : square ∈ (C ×ˢ C) ^ C) (pairOnto : range square = C ×ˢ C)
    (γ : Ordinal V) (indices : (γ : V) ⊆ C) (dc : HistoryChoice (γ : V))
    (α : Ordinal V) (smaller : α ≤ γ) {s : V} (fn : s ∈ θ ^ (α : V)) :
    ∃ β ∈ θ, range s ⊆ β := by
  classical
  obtain ⟨nonzero,closed⟩ := carrierTheta_succClosed least left right distinct paired pairOnto
  letI : IsOrdinal θ := least.1
  have zero : (0 : V) ∈ θ := (IsOrdinal.empty_mem_iff_nonempty (α := θ)).mpr (ne_empty_iff_isNonempty.mp nonzero)
  let T := θ ^ C
  have emptyFn : IsNonempty T := by
    let g := functionGraphOver C (fun _ => (0 : V)) (by definability)
    exact ⟨g,functionGraphOver_function _ _ _ _ fun _ _ => zero⟩
  let exactRange (i q : V) := range q = SetTheory.succ (value s i)
  have rangeDef : ℒₛₑₜ-relation[V] exactRange := by unfold exactRange; definability
  have total (i : V) (hi : i ∈ (α : V)) : ∃ q ∈ T, exactRange i q := by
    have below := (mem_of_mem_functions fn (function_value_entry fn hi)).2
    let v := (least.1.of_mem below).toOrdinal
    have hs : v.succ < least.1.toOrdinal := closed v below
    rcases least.2.2 (v.succ : V) hs with impossible | ⟨q,typed,onto⟩
    · have mem : (v : V) ∈ (v.succ : V) := mem_succ_self _
      rw [impossible] at mem
      exact (not_mem_empty mem).elim
    · exact ⟨q,mem_function_of_mem_function_of_subset typed (le_of_lt hs),onto⟩
  obtain ⟨charts,typed,chartRange⟩ := choose_at_indices α emptyFn (dc.mono smaller T) exactRange rangeDef total
  let read (p : V) := if kpair.π₁ p ∈ (α : V) then value (value charts (kpair.π₁ p)) (kpair.π₂ p) else (0 : V)
  have readDef : ℒₛₑₜ-function₁[V] read := by
    let R (y p : V) := (kpair.π₁ p ∈ (α : V) ∧ y = value (value charts (kpair.π₁ p)) (kpair.π₂ p)) ∨
      (kpair.π₁ p ∉ (α : V) ∧ y = (0 : V))
    have d : ℒₛₑₜ-relation[V] R := by unfold R; definability
    exact d.of_iff fun v => by by_cases h : kpair.π₁ (v 1) ∈ (α : V) <;> simp [R,read,h]
  let q := functionGraphOver (C ×ˢ C) read readDef
  have chartFn (i : V) (hi : i ∈ (α : V)) : value charts i ∈ θ ^ C :=
    (mem_of_mem_functions typed (function_value_entry typed hi)).2
  have qFn : q ∈ θ ^ (C ×ˢ C) := by
    apply functionGraphOver_function
    intro p hp
    obtain ⟨i,_,x,hx,rfl⟩ := mem_prod_iff.mp hp
    by_cases hi : i ∈ (α : V)
    · simpa only [read,kpair.π₁_kpair,kpair.π₂_kpair,ite_eq_left hi] using
        (mem_of_mem_functions (chartFn i hi) (function_value_entry (chartFn i hi) hx)).2
    · simpa only [read,kpair.π₁_kpair,ite_eq_right hi] using zero
  by_contra unbounded
  have surj : range q = θ := by
    apply subset_antisymm (range_subset_of_mem_function qFn)
    intro z hz
    have escapes : ∃ v ∈ range s, v ∉ z := by
      by_contra! h
      exact unbounded ⟨z,hz,h⟩
    obtain ⟨v,hv,outside⟩ := escapes
    obtain ⟨i,atI⟩ := mem_range_iff.mp hv
    have hi := (mem_of_mem_functions fn atI).1
    letI := IsFunction.of_mem fn
    have seen : z ∈ SetTheory.succ v := by
      let zo := (least.1.of_mem hz).toOrdinal
      let vo := (least.1.of_mem (mem_of_mem_functions fn atI).2).toOrdinal
      rcases eq_or_lt_of_le (le_of_not_gt (show ¬vo < zo from outside)) with eq | lt
      · exact mem_succ_iff.mpr (.inl (congrArg Ordinal.val eq))
      · exact mem_succ_iff.mpr (.inr lt)
    have oldRange : range (value charts i) = SetTheory.succ v := (chartRange i hi).trans (congrArg SetTheory.succ (value_of_entry atI))
    obtain ⟨x,atX⟩ := mem_range_iff.mp (oldRange.symm ▸ seen)
    have hx := (mem_of_mem_functions (chartFn i hi) atX).1
    letI := IsFunction.of_mem (chartFn i hi)
    exact mem_range_of_kpair_mem ((functionGraphOver_apply _ _ _ (⟨i,x⟩ₖ : V) z).mpr
      ⟨mem_prod_iff.mpr ⟨i,indices i (smaller i hi),x,hx,rfl⟩,by simp [read,hi,value_of_entry atX]⟩)
  exact least.2.1 (.inr ⟨compose square q,compose_function paired qFn,compose_onto qFn pairOnto surj⟩)

end OpenTuring.SetTheory.OrdinalChoice
