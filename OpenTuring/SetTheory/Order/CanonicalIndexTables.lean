module
public import OpenTuring.SetTheory.Order.CanonicalEnumerationBounds

/-! Actual finite tables of canonical names. A context supplies objects
and their candidate target sets. Replacement records the canonical index
for every valid pair from an arbitrary represented cutoff. Admitting only
indices in a fixed bound preserves their exact names under table equality. -/
@[expose] public section
namespace OpenTuring.SetTheory.Order.CanonicalIndexTables
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Graphs

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

structure Data (V : Type) [SetStructure V] where
  object : V → V → V
  target : V → V → V
  object_defined : ℒₛₑₜ-function₂[V] object
  target_defined : ℒₛₑₜ-function₂[V] target

noncomputable def keys (data : Data V) (context cutoff : V) : V :=
  sep (cutoff ×ˢ cutoff)
    (fun key => data.object context (kpair.π₁ key) ∈ data.target context (kpair.π₂ key))
    (by let _ := data.object_defined; let _ := data.target_defined; definability)

theorem mem_keys (data : Data V) (context cutoff key : V) :
    key ∈ keys data context cutoff ↔ key ∈ cutoff ×ˢ cutoff ∧
      data.object context (kpair.π₁ key) ∈ data.target context (kpair.π₂ key) := mem_sep_iff

theorem pair_mem_keys (data : Data V) (context cutoff first second : V) :
    (⟨first,second⟩ₖ : V) ∈ keys data context cutoff ↔
      first ∈ cutoff ∧ second ∈ cutoff ∧ data.object context first ∈ data.target context second := by
  rw [mem_keys]
  simp only [kpair_mem_iff,kpair.π₁_kpair,kpair.π₂_kpair,and_assoc]

theorem keys_defined (data : Data V) : ℒₛₑₜ-function₂[V] (keys data) := by
  let _ := data.object_defined
  let _ := data.target_defined
  have encoded : ℒₛₑₜ-relation₃[V] (fun output context cutoff =>
      ∀ key, key ∈ output ↔ key ∈ cutoff ×ˢ cutoff ∧
        data.object context (kpair.π₁ key) ∈ data.target context (kpair.π₂ key)) := by definability
  apply encoded.of_iff
  intro inputs
  change inputs 0 = keys data (inputs 1) (inputs 2) ↔ _
  exact mem_ext_iff.trans (by simp only [mem_keys])

noncomputable def name (order : DefinableGlobalWellOrder V) (data : Data V) (context key : V) : V :=
  CanonicalEnumeration.index order (data.target context (kpair.π₂ key)) (data.object context (kpair.π₁ key))

theorem name_defined (order : DefinableGlobalWellOrder V) (data : Data V) : ℒₛₑₜ-function₂[V] (name order data) := by
  let _ := data.object_defined
  let _ := data.target_defined
  let _ := CanonicalEnumeration.index_defined order
  unfold name
  definability

theorem contextName_defined (order : DefinableGlobalWellOrder V) (data : Data V) (context : V) :
    ℒₛₑₜ-function₁[V] (name order data context) :=
  Language.DefinableFunction₂.comp (hF := name_defined order data)
    (Language.DefinableFunction.const context) (Language.DefinableFunction.projection 0)

noncomputable def table (order : DefinableGlobalWellOrder V) (data : Data V) (context cutoff : V) : V :=
  functionGraphOver (keys data context cutoff) (name order data context) (contextName_defined order data context)

theorem table_entry (order : DefinableGlobalWellOrder V) (data : Data V) (context cutoff first second index : V) :
    (⟨(⟨first,second⟩ₖ : V),index⟩ₖ : V) ∈ table order data context cutoff ↔
      first ∈ cutoff ∧ second ∈ cutoff ∧ data.object context first ∈ data.target context second ∧
        index = CanonicalEnumeration.index order (data.target context second) (data.object context first) := by
  rw [table,functionGraphOver_apply,pair_mem_keys]
  simp only [name,kpair.π₁_kpair,kpair.π₂_kpair,and_assoc]

theorem table_defined (order : DefinableGlobalWellOrder V) (data : Data V) : ℒₛₑₜ-function₂[V] (table order data) := by
  let _ := keys_defined data
  let _ := name_defined order data
  have encoded : ℒₛₑₜ-relation₃[V] (fun output context cutoff =>
      ∀ entry, entry ∈ output ↔ ∃ key ∈ keys data context cutoff, entry = (⟨key,name order data context key⟩ₖ : V)) := by
    definability
  apply encoded.of_iff
  intro inputs
  change inputs 0 = table order data (inputs 1) (inputs 2) ↔ _
  exact mem_ext_iff.trans (by simp only [table,mem_functionGraphOver])

theorem table_isFunction (order : DefinableGlobalWellOrder V) (data : Data V) (context cutoff : V) :
    IsFunction (table order data context cutoff) := functionGraphOver_isFunction _ _ _

theorem table_value (order : DefinableGlobalWellOrder V) (data : Data V) {context cutoff first second : V}
    (firstIn : first ∈ cutoff) (secondIn : second ∈ cutoff) (inside : data.object context first ∈ data.target context second) :
    value (table order data context cutoff) (⟨first,second⟩ₖ : V) =
      CanonicalEnumeration.index order (data.target context second) (data.object context first) := by
  let _ := table_isFunction order data context cutoff
  exact value_of_entry ((table_entry order data context cutoff first second _).mpr ⟨firstIn,secondIn,inside,rfl⟩)

noncomputable def admitted (bound graph : V) : V :=
  sep graph (fun entry => kpair.π₂ entry ∈ bound) (by definability)

theorem mem_admitted (bound graph entry : V) : entry ∈ admitted bound graph ↔ entry ∈ graph ∧ kpair.π₂ entry ∈ bound :=
  mem_sep_iff

theorem admitted_entry (bound graph source index : V) :
    (⟨source,index⟩ₖ : V) ∈ admitted bound graph ↔ (⟨source,index⟩ₖ : V) ∈ graph ∧ index ∈ bound := by
  rw [mem_admitted,kpair.π₂_kpair]

theorem admitted_defined : ℒₛₑₜ-function₂[V] (admitted : V → V → V) := by
  have encoded : ℒₛₑₜ-relation₃[V] (fun output bound graph =>
      ∀ entry, entry ∈ output ↔ entry ∈ graph ∧ kpair.π₂ entry ∈ bound) := by definability
  apply encoded.of_iff
  intro inputs
  change inputs 0 = admitted (inputs 1) (inputs 2) ↔ _
  exact mem_ext_iff.trans (by simp only [mem_admitted])

theorem named_index_of_admitted_eq (order : DefinableGlobalWellOrder V) (data : Data V)
    {left right cutoff bound first second : V}
    (same : admitted bound (table order data left cutoff) = admitted bound (table order data right cutoff))
    (firstIn : first ∈ cutoff) (secondIn : second ∈ cutoff)
    (inside : data.object left first ∈ data.target left second)
    (admittedIndex : CanonicalEnumeration.index order (data.target left second) (data.object left first) ∈ bound) :
    data.object right first ∈ data.target right second ∧
      CanonicalEnumeration.index order (data.target right second) (data.object right first) =
        CanonicalEnumeration.index order (data.target left second) (data.object left first) := by
  have original := (table_entry order data left cutoff first second _).mpr ⟨firstIn,secondIn,inside,rfl⟩
  have admittedOriginal := (admitted_entry bound _ _ _).mpr ⟨original,admittedIndex⟩
  have transferred := (admitted_entry bound (table order data right cutoff) _ _).mp (same ▸ admittedOriginal)
  have result := (table_entry order data right cutoff first second _).mp transferred.1
  exact ⟨result.2.2.1,result.2.2.2.symm⟩

theorem named_index_of_admitted_agreement (order : DefinableGlobalWellOrder V) (data : Data V)
    {left right cutoff bound first second : V}
    (same : ∀ entry, kpair.π₂ entry ∈ bound →
      (entry ∈ table order data left cutoff ↔ entry ∈ table order data right cutoff))
    (firstIn : first ∈ cutoff) (secondIn : second ∈ cutoff)
    (inside : data.object left first ∈ data.target left second)
    (admittedIndex : CanonicalEnumeration.index order (data.target left second) (data.object left first) ∈ bound) :
    data.object right first ∈ data.target right second ∧
      CanonicalEnumeration.index order (data.target right second) (data.object right first) =
        CanonicalEnumeration.index order (data.target left second) (data.object left first) := by
  apply named_index_of_admitted_eq order data ?_ firstIn secondIn inside admittedIndex
  apply mem_ext_iff.mpr
  intro entry
  rw [mem_admitted,mem_admitted]
  constructor
  · rintro ⟨present,within⟩
    exact ⟨(same entry within).mp present,within⟩
  · rintro ⟨present,within⟩
    exact ⟨(same entry within).mpr present,within⟩

theorem index_bounded (order : DefinableGlobalWellOrder V) (data : Data V)
    {context first second upper : V} (injection : data.target context second ≤# upper)
    (inside : data.object context first ∈ data.target context second) :
    CanonicalEnumeration.index order (data.target context second) (data.object context first) ∈
      order.subsetPredecessorBound upper :=
  CanonicalEnumeration.index_bounded_of_injection order injection inside

theorem table_bounded (order : DefinableGlobalWellOrder V) (data : Data V)
    {context cutoff upper : V} (injections : ∀ second ∈ cutoff, data.target context second ≤# upper) :
    table order data context cutoff ⊆ (cutoff ×ˢ cutoff) ×ˢ order.subsetPredecessorBound upper := by
  intro entry present
  obtain ⟨key,keyIn,rfl⟩ := (mem_functionGraphOver ..).mp present
  have keyProperties := (mem_keys data context cutoff key).mp keyIn
  obtain ⟨first,firstIn,second,secondIn,rfl⟩ := mem_prod_iff.mp keyProperties.1
  have inside : data.object context first ∈ data.target context second := by
    simpa only [kpair.π₁_kpair,kpair.π₂_kpair] using keyProperties.2
  apply kpair_mem_iff.mpr
  refine ⟨kpair_mem_iff.mpr ⟨firstIn,secondIn⟩,?_⟩
  simpa only [name,kpair.π₁_kpair,kpair.π₂_kpair] using index_bounded order data (injections second secondIn) inside

end OpenTuring.SetTheory.Order.CanonicalIndexTables
