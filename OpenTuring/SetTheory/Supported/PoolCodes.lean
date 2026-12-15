module
public import OpenTuring.SetTheory.Order.ClosedPoolOperations
public import OpenTuring.SetTheory.Order.PairComparison

/-! Tagged codes for the bipartite pool used by supported set
constructions.  Vertices, prescribed lists, and incidence are ordinary
host sets and first-order predicates. -/
@[expose] public section

namespace OpenTuring.SetTheory.Supported.Pool

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

noncomputable def atomCode (prescribed tag : V) : V := ⟨(0 : V), ⟨prescribed, tag⟩ₖ⟩ₖ

noncomputable def labelCode (reservoir slot prescribed tag : V) : V :=
  ⟨(1 : V), ⟨reservoir, ⟨slot, ⟨prescribed, tag⟩ₖ⟩ₖ⟩ₖ⟩ₖ

def IsAtom (a : V) : Prop := ∃ prescribed tag, a = atomCode prescribed tag

def IsLabel (b : V) : Prop := ∃ reservoir slot prescribed tag, b = labelCode reservoir slot prescribed tag

noncomputable def atomList (a : V) : V := kpair.π₁ (kpair.π₂ a)
noncomputable def labelList (b : V) : V := kpair.π₁ (kpair.π₂ (kpair.π₂ (kpair.π₂ b)))
noncomputable def reservoir (b : V) : V := kpair.π₁ (kpair.π₂ b)
noncomputable def slot (b : V) : V := kpair.π₁ (kpair.π₂ (kpair.π₂ b))

def Incidence (a b : V) : Prop := b ∈ atomList a ∨ a ∈ labelList b

theorem isAtom_defined : ℒₛₑₜ-predicate[V] (IsAtom : V → Prop) := by
  unfold IsAtom atomCode
  definability

theorem isLabel_defined : ℒₛₑₜ-predicate[V] (IsLabel : V → Prop) := by
  unfold IsLabel labelCode
  definability

theorem incidence_defined : ℒₛₑₜ-relation[V] (Incidence : V → V → Prop) := by
  unfold Incidence atomList labelList
  definability

noncomputable def atoms (pool : V) : V := sep pool IsAtom isAtom_defined
noncomputable def labels (pool : V) : V := sep pool IsLabel isLabel_defined

theorem mem_atoms (pool a : V) : a ∈ atoms pool ↔ a ∈ pool ∧ IsAtom a := mem_sep_iff
theorem mem_labels (pool b : V) : b ∈ labels pool ↔ b ∈ pool ∧ IsLabel b := mem_sep_iff

@[simp] theorem atomList_code (prescribed tag : V) : atomList (atomCode prescribed tag) = prescribed := by
  simp only [atomList, atomCode, kpair.π₁_kpair, kpair.π₂_kpair]

@[simp] theorem labelList_code (r s prescribed tag : V) : labelList (labelCode r s prescribed tag) = prescribed := by
  simp only [labelList, labelCode, kpair.π₁_kpair, kpair.π₂_kpair]

@[simp] theorem reservoir_code (r s prescribed tag : V) : reservoir (labelCode r s prescribed tag) = r := by
  simp only [reservoir, labelCode, kpair.π₁_kpair, kpair.π₂_kpair]

@[simp] theorem slot_code (r s prescribed tag : V) : slot (labelCode r s prescribed tag) = s := by
  simp only [slot, labelCode, kpair.π₁_kpair, kpair.π₂_kpair]

theorem atomCode_injective {p t q u : V} (same : atomCode p t = atomCode q u) : p = q ∧ t = u :=
  kpair_inj (kpair_inj same).2

theorem labelCode_injective {r s p t r' s' q u : V}
    (same : labelCode r s p t = labelCode r' s' q u) : r = r' ∧ s = s' ∧ p = q ∧ t = u := by
  have first := kpair_inj (kpair_inj same).2
  have second := kpair_inj first.2
  exact ⟨first.1, second.1, kpair_inj second.2⟩

theorem atom_not_label {a : V} (atom : IsAtom a) (label : IsLabel a) : False := by
  obtain ⟨p, t, rfl⟩ := atom
  obtain ⟨r, s, q, u, same⟩ := label
  exact zero_ne_one (kpair_inj same).1

theorem atomCode_in {order : DefinableGlobalWellOrder V} {pool p t : V}
    (closed : ClosedPool order pool) (prescribed : p ∈ pool) (tag : t ∈ pool) : atomCode p t ∈ pool :=
  closed.orderedPair (closed.natural zero_mem_ω) (closed.orderedPair prescribed tag)

theorem labelCode_in {order : DefinableGlobalWellOrder V} {pool r s p t : V}
    (closed : ClosedPool order pool) (reservoir : r ∈ pool) (slot : s ∈ pool)
    (prescribed : p ∈ pool) (tag : t ∈ pool) : labelCode r s p t ∈ pool :=
  closed.orderedPair (closed.natural one_mem_ω)
    (closed.orderedPair reservoir (closed.orderedPair slot (closed.orderedPair prescribed tag)))

theorem atom_list_before (order : DefinableGlobalWellOrder V) (p t : V) :
    order.relation p (atomCode p t) :=
  order.trans (order.first_before_pair p t) (order.second_before_pair 0 (⟨p, t⟩ₖ : V))

theorem atom_tag_before (order : DefinableGlobalWellOrder V) (p t : V) :
    order.relation t (atomCode p t) :=
  order.trans (order.second_before_pair p t) (order.second_before_pair 0 (⟨p, t⟩ₖ : V))

theorem label_payload_before (order : DefinableGlobalWellOrder V) (r s p t : V) :
    order.relation (⟨p, t⟩ₖ : V) (labelCode r s p t) :=
  order.trans (order.second_before_pair s (⟨p, t⟩ₖ : V))
    (order.trans (order.second_before_pair r (⟨s, ⟨p, t⟩ₖ⟩ₖ : V))
      (order.second_before_pair 1 (⟨r, ⟨s, ⟨p, t⟩ₖ⟩ₖ⟩ₖ : V)))

theorem label_list_before (order : DefinableGlobalWellOrder V) (r s p t : V) :
    order.relation p (labelCode r s p t) :=
  order.trans (order.first_before_pair p t) (label_payload_before order r s p t)

theorem label_tag_before (order : DefinableGlobalWellOrder V) (r s p t : V) :
    order.relation t (labelCode r s p t) :=
  order.trans (order.second_before_pair p t) (label_payload_before order r s p t)

theorem atom_member_before (order : DefinableGlobalWellOrder V) {a x : V}
    (atom : IsAtom a) (member : x ∈ atomList a) : order.relation x a := by
  obtain ⟨p, t, rfl⟩ := atom
  rw [atomList_code] at member
  exact order.trans (order.membership member) (atom_list_before order p t)

theorem label_member_before (order : DefinableGlobalWellOrder V) {b x : V}
    (label : IsLabel b) (member : x ∈ labelList b) : order.relation x b := by
  obtain ⟨r, s, p, t, rfl⟩ := label
  rw [labelList_code] at member
  exact order.trans (order.membership member) (label_list_before order r s p t)

end OpenTuring.SetTheory.Supported.Pool
