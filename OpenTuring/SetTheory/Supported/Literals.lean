module
public import OpenTuring.SetTheory.Supported.PoolGenericity
public import OpenTuring.SetTheory.Supported.PoolSyntax

/-! Literal litters are actual set-coded raw preobjects.  Their labels
are recovered from their atom neighbourhoods by the proved pool genericity. -/
@[expose] public section

namespace OpenTuring.SetTheory.Supported

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order

def neighbourhoodDef : SetTheorySemisentence 3 :=
  f“out pool label. ∀ atom, atom ∈ out ↔ atom ∈ pool ∧ !Pool.isAtomDef atom ∧ !Pool.incidenceDef atom label”

def literalDef : SetTheorySemisentence 3 :=
  f“out pool label. out = !kpair.dfn (!Pool.zeroDef) (!neighbourhoodDef pool label)”

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

noncomputable def neighbourhood (pool label : V) : V :=
  sep (Pool.atoms pool) (fun atom => Pool.Incidence atom label)
    (by let _ := Pool.incidence_defined (V := V); definability)

noncomputable def literal (pool label : V) : V := ⟨(0 : V), neighbourhood pool label⟩ₖ

theorem mem_neighbourhood (pool label atom : V) :
    atom ∈ neighbourhood pool label ↔ atom ∈ Pool.atoms pool ∧ Pool.Incidence atom label := mem_sep_iff

theorem neighbourhood_defines : ℒₛₑₜ-function₂[V] (neighbourhood : V → V → V) via neighbourhoodDef :=
  .mk fun v => by
    simp [neighbourhoodDef, Pool.isAtom_defines.iff, Pool.incidence_defines.iff,
      mem_ext_iff (y := neighbourhood (v 1) (v 2)), mem_neighbourhood, Pool.mem_atoms, and_assoc]

theorem literal_defines : ℒₛₑₜ-function₂[V] (literal : V → V → V) via literalDef :=
  .mk fun v => by
    simp [literalDef, Pool.zeroDef_defines.iff, neighbourhood_defines.iff, kpair.defined.iff, literal]

theorem neighbourhood_defined : ℒₛₑₜ-function₂[V] (neighbourhood : V → V → V) := neighbourhood_defines.to_definable

theorem literal_defined : ℒₛₑₜ-function₂[V] (literal : V → V → V) := literal_defines.to_definable

@[simp] theorem literal_level (pool label : V) : kpair.π₁ (literal pool label) = 0 := by
  simp only [literal, kpair.π₁_kpair]

@[simp] theorem literal_contents (pool label : V) : kpair.π₂ (literal pool label) = neighbourhood pool label := by
  simp only [literal, kpair.π₂_kpair]

theorem neighbourhood_nonempty {order : DefinableGlobalWellOrder V} {pool label : V}
    (closed : ClosedPool order pool) (labelIn : label ∈ Pool.labels pool) :
    IsNonempty (neighbourhood pool label) := by
  obtain ⟨atom, atomIn, positive, _, _⟩ := Pool.generic_atom closed (subset_refl pool)
    (closed.singleton ((Pool.mem_labels pool label).mp labelIn).1) closed.empty closed.empty
    (fun _ _ member => not_mem_empty member) (fun _ member => (not_mem_empty member).elim)
  exact ⟨atom, (mem_neighbourhood pool label atom).mpr ⟨atomIn, positive label (mem_singleton_iff.mpr rfl)⟩⟩

theorem literal_injective {order : DefinableGlobalWellOrder V} {pool first second : V}
    (closed : ClosedPool order pool) (one : first ∈ Pool.labels pool) (two : second ∈ Pool.labels pool)
    (same : literal pool first = literal pool second) : first = second := by
  have contents : neighbourhood pool first = neighbourhood pool second := (kpair_inj same).2
  apply Pool.labels_extensional closed one two
  intro atom inside
  constructor
  · intro adjacent
    exact ((mem_neighbourhood pool second atom).mp
      (contents ▸ (mem_neighbourhood pool first atom).mpr ⟨inside, adjacent⟩)).2
  · intro adjacent
    exact ((mem_neighbourhood pool first atom).mp
      (contents.symm ▸ (mem_neighbourhood pool second atom).mpr ⟨inside, adjacent⟩)).2

theorem neighbourhood_in_outer {order : DefinableGlobalWellOrder V} {outer pool label : V}
    (closed : ClosedPool order outer) (poolIn : pool ∈ outer) : neighbourhood pool label ∈ outer :=
  closed.subsets pool poolIn _ (fun atom member =>
    ((Pool.mem_atoms pool atom).mp ((mem_neighbourhood pool label atom).mp member).1).1)

theorem literal_in_outer {order : DefinableGlobalWellOrder V} {outer pool label : V}
    (closed : ClosedPool order outer) (poolIn : pool ∈ outer) : literal pool label ∈ outer :=
  closed.orderedPair (closed.natural zero_mem_ω) (neighbourhood_in_outer closed poolIn)

end OpenTuring.SetTheory.Supported
