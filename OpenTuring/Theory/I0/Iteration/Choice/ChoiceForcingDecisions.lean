module
public import OpenTuring.Theory.I0.Iteration.Choice.ChoiceForcingClosure
public import OpenTuring.SetTheory.Classes.TransitiveClass
public import OpenTuring.SetTheory.Rank.FoundationSemantics

public section

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.SetTheory.OrdinalChoice

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Choice OpenTuring.SetTheory.Graphs

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

@[expose] def Supports (Q r x p : V) : Prop :=
  ∃ q ∈ Q, q ⊆ p ∧ (⟨x,q⟩ₖ : V) ∈ r

private def Decides (Q r x p : V) : Prop :=
  Supports Q r x p ∨ ∀ q ∈ Q, p ⊆ q → ¬Supports Q r x q

private theorem decision_defined (Q r : V) : ℒₛₑₜ-relation[V] (Decides Q r) := by
  have supports : ℒₛₑₜ-relation[V] (Supports Q r) := by unfold Supports; definability
  unfold Decides
  definability

private theorem all_decisions_definable (Q r X : V) :
    ℒₛₑₜ-predicate[V] (fun p => ∀ x ∈ X, Decides Q r x p) := by
  have := decision_defined Q r
  definability

theorem supports_definable_at (Q r p : V) : ℒₛₑₜ-predicate[V] (fun x => Supports Q r x p) := by
  unfold Supports
  definability

private theorem supports_mono {Q r x p q : V} (pq : p ⊆ q) : Supports Q r x p → Supports Q r x q := by
  rintro ⟨t,ht,before,hit⟩
  exact ⟨t,ht,subset_trans before pq,hit⟩

private theorem decides_dense {Q r x p : V} (hp : p ∈ Q) : ∃ q ∈ Q, p ⊆ q ∧ Decides Q r x q := by
  by_cases possible : ∃ q ∈ Q, p ⊆ q ∧ Supports Q r x q
  · obtain ⟨q,hq,le,yes⟩ := possible
    exact ⟨q,hq,le,.inl yes⟩
  · exact ⟨p,hp,subset_refl _,.inr fun q hq le yes => possible ⟨q,hq,le,yes⟩⟩

private theorem decides_open {Q r x p q : V} (pq : p ⊆ q) : Decides Q r x p → Decides Q r x q := by
  rintro (yes | no)
  · exact .inl (supports_mono pq yes)
  · exact .inr fun t ht qt => no t ht (subset_trans pq qt)

private theorem meet_definable_dense (γ : Ordinal V) {Q p : V} (start : p ∈ Q)
    (dc : HistoryChoiceOn (γ : V) Q)
    (closed : ∀ α : Ordinal V, α ≤ γ → ∀ s ∈ Q ^ (α : V), ChainAbove p s →
      ∃ q ∈ Q, p ⊆ q ∧ ∀ i ∈ (α : V), value s i ⊆ q)
    (R : V → V → Prop) (defR : ℒₛₑₜ-relation[V] R)
    (dense : ∀ i ∈ (γ : V), ∀ t ∈ Q, ∃ q ∈ Q, t ⊆ q ∧ R i q)
    (opened : ∀ i ∈ (γ : V), ∀ t, R i t → ∀ q ∈ Q, t ⊆ q → R i q) :
    ∃ q ∈ Q, p ⊆ q ∧ ∀ i ∈ (γ : V), R i q := by
  let D (i : V) := sep Q (R i) (by definability)
  have dSpec (i p : V) : p ∈ D i ↔ p ∈ Q ∧ R i p := mem_sep_iff
  have defD : ℒₛₑₜ-function₁[V] D := by
    let spec (d i : V) := ∀ p, p ∈ d ↔ p ∈ Q ∧ R i p
    have defined : ℒₛₑₜ-relation[V] spec := by unfold spec; definability
    exact defined.of_iff fun v => by
      change v 0 = D (v 1) ↔ ∀ p, p ∈ v 0 ↔ p ∈ Q ∧ R (v 1) p
      rw [mem_ext_iff]
      simp only [dSpec]
  let ds := functionGraphOver (γ : V) D defD
  have dsFn : ds ∈ (℘ Q) ^ (γ : V) := functionGraphOver_function _ _ _ _ fun i _ =>
    mem_power_iff.mpr fun p hp => ((dSpec i p).mp hp).1
  letI := IsFunction.of_mem dsFn
  have reads (i : V) (hi : i ∈ (γ : V)) : value ds i = D i :=
    value_of_entry ((functionGraphOver_apply _ _ _ _ _).mpr ⟨hi,rfl⟩)
  obtain ⟨q,hq,above,meets⟩ := meet_dense_sequence γ (D := ds) start dc closed
    (fun i hi t ht => by
      obtain ⟨q,hq,strong,yes⟩ := dense i hi t ht
      exact ⟨q,hq,strong,(reads i hi).symm ▸ (dSpec i q).mpr ⟨hq,yes⟩⟩)
    (fun i hi t ht q hq strong => by
      rw [reads i hi] at ht ⊢
      exact (dSpec i q).mpr ⟨hq,opened i hi t ((dSpec i t).mp ht).2 q hq strong⟩)
  exact ⟨q,hq,above,fun i hi => ((dSpec i q).mp ((reads i hi) ▸ meets i hi)).2⟩

/-- Conditions deciding every potential member are dense for the
partial-surjection forcing, when the ground domain has an enumeration of
length γ, γ-choice holds, and θ has cofinality greater than γ. -/
theorem simultaneous_decisions {θ γ : Ordinal V} {C X enum : V}
    (enumerates : enum ∈ X ^ (γ : V)) (onto : range enum = X)
    (bounded : ∀ α : Ordinal V, α ≤ γ → ∀ f ∈ (θ : V) ^ (α : V), ∃ β ∈ (θ : V), range f ⊆ β)
    (dc : HistoryChoice (γ : V)) (r : V) :
    let Q := historySpace (θ : V) C
    ∃ B ⊆ Q, (∀ p ∈ Q, ∃ q ∈ B, p ⊆ q) ∧
      ∀ q ∈ B, ∀ x ∈ X, Supports Q r x q ∨ ∀ t ∈ Q, q ⊆ t → ¬Supports Q r x t := by
  let Q := historySpace (θ : V) C
  let R (i p : V) := Decides Q r (value enum i) p
  have defR : ℒₛₑₜ-relation[V] R := by have := decision_defined Q r; unfold R; definability
  let good (p : V) := ∀ x ∈ X, Decides Q r x p
  have goodDef : ℒₛₑₜ-predicate[V] good := all_decisions_definable Q r X
  let B := sep Q good goodDef
  have goodAt (p : V) : p ∈ B ↔ p ∈ Q ∧ good p := mem_sep_iff
  refine ⟨B,fun p hp => ((goodAt p).mp hp).1,fun p hp => ?_,fun q hq => ((goodAt q).mp hq).2⟩
  obtain ⟨q,hq,above,all⟩ := meet_definable_dense γ hp (dc Q)
    (fun α le s sf => surjection_chain_closed bounded hp α le sf) R defR
    (fun i _ t ht => decides_dense (x := value enum i) (r := r) ht)
    (fun _ _ _ ht _ _ strong => decides_open strong ht)
  refine ⟨q,(goodAt q).mpr ⟨hq,fun x hx => ?_⟩,above⟩
  obtain ⟨i,hit⟩ := mem_range_iff.mp (onto.symm ▸ hx)
  have hi := (mem_of_mem_functions enumerates hit).1
  letI := IsFunction.of_mem enumerates
  simpa only [R,value_of_entry hit] using all i hi

/-- A countable union of stages can be handled without choosing a
single enumeration of the union. First decide one entire stage at a
time, then meet the resulting countable family of dense open sets. -/
theorem countable_union_decisions {θ γ : Ordinal V} {C X : V} (omegaLe : Ordinal.ω (V := V) ≤ γ)
    (bounded : ∀ α : Ordinal V, α ≤ γ → ∀ f ∈ (θ : V) ^ (α : V), ∃ β ∈ (θ : V), range f ⊆ β)
    (dc : HistoryChoice (γ : V)) (stage : V → V) (stageDef : ℒₛₑₜ-function₁[V] stage)
    (covers : ∀ x ∈ X, ∃ n ∈ (ω : V), x ∈ stage n)
    (enumerated : ∀ n ∈ (ω : V), ∃ α : Ordinal V, α ≤ γ ∧ ∃ f ∈ stage n ^ (α : V), range f = stage n)
    (r : V) :
    let Q := historySpace (θ : V) C
    ∃ B ⊆ Q, (∀ p ∈ Q, ∃ q ∈ B, p ⊆ q) ∧
      ∀ q ∈ B, ∀ x ∈ X, Supports Q r x q ∨ ∀ t ∈ Q, q ⊆ t → ¬Supports Q r x t := by
  let Q := historySpace (θ : V) C
  let R (n p : V) := ∀ x ∈ stage n, Decides Q r x p
  have defR : ℒₛₑₜ-relation[V] R := by
    have := decision_defined Q r
    unfold R
    definability
  let B := sep Q (fun q => ∀ x ∈ X, Decides Q r x q) (all_decisions_definable Q r X)
  have read (p : V) : p ∈ B ↔ p ∈ Q ∧ ∀ x ∈ X, Decides Q r x p := mem_sep_iff
  refine ⟨B,fun p hp => ((read p).mp hp).1,fun p hp => ?_,fun p hp => ((read p).mp hp).2⟩
  have dense (n : V) (hn : n ∈ (ω : V)) (t : V) (ht : t ∈ Q) : ∃ q ∈ Q, t ⊆ q ∧ R n q := by
    obtain ⟨α,le,f,fn,onto⟩ := enumerated n hn
    obtain ⟨d,sub,thick,law⟩ := simultaneous_decisions (C := C) fn onto
      (fun β small => bounded β (small.trans le)) (dc.mono le) r
    obtain ⟨q,hq,above⟩ := thick t ht
    exact ⟨q,sub q hq,above,law q hq⟩
  obtain ⟨q,hq,strong,meets⟩ := meet_definable_dense (Ordinal.ω (V := V)) hp (dc.mono omegaLe Q)
    (fun α le s sf => surjection_chain_closed bounded hp α (le.trans omegaLe) sf) R defR dense
    (fun _ _ _ ht _ _ stronger x hx => decides_open stronger (ht x hx))
  refine ⟨q,(read q).mpr ⟨hq,fun x hx => ?_⟩,strong⟩
  obtain ⟨n,hn,inside⟩ := covers x hx
  exact meets n hn x inside

end OpenTuring.SetTheory.OrdinalChoice
