module
public import OpenTuring.SetTheory.Choice.CodedOrdinalCover
public import OpenTuring.SetTheory.Choice.CoveredSuccessors
public import OpenTuring.SetTheory.Choice.CodedHistorySurjection
public import OpenTuring.SetTheory.Forcing.Choice

@[expose] public section

open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory.Graphs (function_value_entry)

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.SetTheory.Forcing.ClosedChoice
open OpenTuring.SetTheory
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Graphs
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Preserve the domain of a history and take one coordinate of each
of its entries. The graph is constructed by ground Replacement. -/
theorem coordinate_def (F : V → V) (d : ℒₛₑₜ-function₁[V] F) :
    ℒₛₑₜ-function₂[V] (fun h i : V => F (value h i)) := by definability

noncomputable def projectHistory (F : V → V) (d : ℒₛₑₜ-function₁[V] F) (h : V) : V :=
  parameterGraph (fun s i => F (value s i)) (coordinate_def F d) (domain h) h

theorem projectHistory_definable (F : V → V) (d : ℒₛₑₜ-function₁[V] F) :
    ℒₛₑₜ-function₁[V] (projectHistory F d) := by
  have := parameterGraph_definable (fun s i => F (value s i)) (coordinate_def F d)
  unfold projectHistory
  definability

theorem restriction_fn {s X A D : V} (fn : s ∈ X ^ D) (sub : A ⊆ D) : s ↾ A ∈ X ^ A := by
  apply mem_function.intro
  · intro p hp
    obtain ⟨edge,i,hi,y,rfl⟩ := mem_restrict_iff.mp hp
    exact mem_prod_iff.mpr ⟨i,hi,y,(mem_of_mem_functions fn edge).2,rfl⟩
  · intro i hi
    obtain ⟨y,edge,uniq⟩ := exists_unique_of_mem_function fn i (sub _ hi)
    exact ⟨y,kpair_mem_restrict_iff.mpr ⟨edge,hi⟩,fun z hz => uniq z (kpair_mem_restrict_iff.mp hz).1⟩

theorem restricted_value {s X A D : V} (fn : s ∈ X ^ D) (sub : A ⊆ D) {i : V} (hi : i ∈ A) :
    value (s ↾ A) i = value s i := by
  let := IsFunction.of_mem (restriction_fn fn sub)
  exact value_of_entry (kpair_mem_restrict_iff.mpr ⟨function_value_entry fn (sub _ hi),hi⟩)

theorem project_fn {F : V → V} {d : ℒₛₑₜ-function₁[V] F} {h A D B : V} (fn : h ∈ A ^ D)
    (maps : ∀ z ∈ A, F z ∈ B) : projectHistory F d h ∈ B ^ D := by
  have bounded (i : V) (hi : i ∈ domain h) : F (value h i) ∈ B :=
    maps _ ((mem_of_mem_functions fn (function_value_entry fn (domain_eq_of_mem_function fn ▸ hi))).2)
  exact domain_eq_of_mem_function fn ▸ parameterGraph_function _ (coordinate_def F d) (domain h) B h bounded

theorem project_at {F : V → V} {d : ℒₛₑₜ-function₁[V] F} {h A D B i : V} (fn : h ∈ A ^ D)
    (maps : ∀ z ∈ A, F z ∈ B) (hi : i ∈ D) : value (projectHistory F d h) i = F (value h i) := by
  let := IsFunction.of_mem (project_fn (d := d) fn maps)
  exact value_of_entry ((parameterGraph_apply _ (coordinate_def F d) _ _ _ _).mpr ⟨(domain_eq_of_mem_function fn).symm ▸ hi,rfl⟩)

theorem project_restrict {F : V → V} {d : ℒₛₑₜ-function₁[V] F} {h A D B i : V}
    (fn : h ∈ A ^ D) (maps : ∀ z ∈ A, F z ∈ B) (sub : i ⊆ D) :
    projectHistory F d (h ↾ i) = (SetTheory.restrict (projectHistory F d h) i) := by
  have left := project_fn (d := d) (restriction_fn fn sub) maps
  have right := restriction_fn (project_fn (d := d) fn maps) sub
  apply mem_ext_iff.mpr
  intro p
  constructor
  · intro hp
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_prod_iff.mp (subset_prod_of_mem_function left p hp)
    have read := (parameterGraph_apply _ (coordinate_def F d) _ _ _ _).mp hp
    have same := read.2.trans (congrArg F (restricted_value fn sub hx))
    exact kpair_mem_restrict_iff.mpr ⟨(parameterGraph_apply _ (coordinate_def F d) _ _ _ _).mpr
      ⟨(domain_eq_of_mem_function fn).symm ▸ sub x hx,same⟩,hx⟩
  · intro hp
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_prod_iff.mp (subset_prod_of_mem_function right p hp)
    have read := (parameterGraph_apply _ (coordinate_def F d) _ _ _ _).mp (kpair_mem_restrict_iff.mp hp).1
    exact (parameterGraph_apply _ (coordinate_def F d) _ _ _ _).mpr
      ⟨(domain_eq_of_mem_function (restriction_fn fn sub)).symm ▸ hx,read.2.trans (congrArg F (restricted_value fn sub hx)).symm⟩

theorem fst_mem {q Q B : V} (hq : q ∈ Q ×ˢ B) : kpair.π₁ q ∈ Q := by
  obtain ⟨p,hp,b,_,rfl⟩ := mem_prod_iff.mp hq
  simpa only [kpair.π₁_kpair] using hp

theorem snd_mem {q Q B : V} (hq : q ∈ Q ×ˢ B) : kpair.π₂ q ∈ B := by
  obtain ⟨p,_,b,hb,rfl⟩ := mem_prod_iff.mp hq
  simpa only [kpair.π₂_kpair] using hb

/-- A lower bound for each ground-coded descending sequence starting
below a given condition, including the full length γ. -/
def ClosedThrough (Q order : V) (γ : Ordinal V) : Prop :=
  ∀ p ∈ Q, ∀ α : Ordinal V, α ≤ γ → ∀ s ∈ Q ^ α.val,
    (∀ i ∈ α.val, Refines order (value s i) p ∧ ∀ k ∈ i, Refines order (value s i) (value s k)) →
    ∃ q ∈ Q, Refines order q p ∧ ∀ i ∈ α.val, Refines order q (value s i)

end OpenTuring.SetTheory.Forcing.ClosedChoice
