module
public import OpenTuring.SetTheory.Supported.PoolCodes

/-! Explicit fresh witnesses for every incidence condition over a closed
subpool.  Order comparisons rule out reverse-list edges and old vertices. -/
@[expose] public section

namespace OpenTuring.SetTheory.Supported.Pool

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

noncomputable def freshAtom (positive negative excluded : V) : V :=
  atomCode positive (⟨negative, excluded⟩ₖ : V)

noncomputable def freshLabel (r s positive negative excluded : V) : V :=
  labelCode r s positive (⟨negative, excluded⟩ₖ : V)

theorem freshAtom_isAtom (positive negative excluded : V) : IsAtom (freshAtom positive negative excluded) :=
  ⟨positive, ⟨negative, excluded⟩ₖ, rfl⟩

theorem freshLabel_isLabel (r s positive negative excluded : V) :
    IsLabel (freshLabel r s positive negative excluded) :=
  ⟨r, s, positive, ⟨negative, excluded⟩ₖ, rfl⟩

theorem freshAtom_in {order : DefinableGlobalWellOrder V} {pool p n z : V}
    (closed : ClosedPool order pool) (positive : p ∈ pool) (negative : n ∈ pool) (excluded : z ∈ pool) :
    freshAtom p n z ∈ pool := atomCode_in closed positive (closed.orderedPair negative excluded)

theorem freshLabel_in {order : DefinableGlobalWellOrder V} {pool r s p n z : V}
    (closed : ClosedPool order pool) (reservoir : r ∈ pool) (slot : s ∈ pool)
    (positive : p ∈ pool) (negative : n ∈ pool) (excluded : z ∈ pool) :
    freshLabel r s p n z ∈ pool := labelCode_in closed reservoir slot positive (closed.orderedPair negative excluded)

theorem freshAtom_positive {p n z b : V} (member : b ∈ p) : Incidence (freshAtom p n z) b :=
  .inl (by simpa only [freshAtom, atomList_code] using member)

theorem freshLabel_positive {r s p n z a : V} (member : a ∈ p) : Incidence a (freshLabel r s p n z) :=
  .inr (by simpa only [freshLabel, labelList_code] using member)

theorem freshAtom_negative (order : DefinableGlobalWellOrder V) {p n z b : V}
    (disjoint : ∀ x ∈ p, x ∉ n) (label : IsLabel b) (member : b ∈ n) :
    ¬Incidence (freshAtom p n z) b := by
  rintro (own | reverse)
  · have inPositive : b ∈ p := by simpa only [freshAtom, atomList_code] using own
    exact disjoint b inPositive member
  · have below : order.relation b (freshAtom p n z) := order.trans (order.membership member)
      (order.trans (order.first_before_pair n z) (atom_tag_before order p (⟨n, z⟩ₖ : V)))
    exact order.asymmetric below (label_member_before order label reverse)

theorem freshLabel_negative (order : DefinableGlobalWellOrder V) {r s p n z a : V}
    (disjoint : ∀ x ∈ p, x ∉ n) (atom : IsAtom a) (member : a ∈ n) :
    ¬Incidence a (freshLabel r s p n z) := by
  rintro (reverse | own)
  · have below : order.relation a (freshLabel r s p n z) := order.trans (order.membership member)
      (order.trans (order.first_before_pair n z) (label_tag_before order r s p (⟨n, z⟩ₖ : V)))
    exact order.asymmetric below (atom_member_before order atom reverse)
  · have inPositive : a ∈ p := by simpa only [freshLabel, labelList_code] using own
    exact disjoint a inPositive member

theorem freshAtom_outside (order : DefinableGlobalWellOrder V) (p n z : V) : freshAtom p n z ∉ z := by
  intro old
  have above := order.trans (order.second_before_pair n z) (atom_tag_before order p (⟨n, z⟩ₖ : V))
  exact order.asymmetric above (order.membership old)

theorem freshLabel_outside (order : DefinableGlobalWellOrder V) (r s p n z : V) :
    freshLabel r s p n z ∉ z := by
  intro old
  have above := order.trans (order.second_before_pair n z) (label_tag_before order r s p (⟨n, z⟩ₖ : V))
  exact order.asymmetric above (order.membership old)

theorem generic_atom {order : DefinableGlobalWellOrder V} {small pool p n z : V}
    (closed : ClosedPool order small) (included : small ⊆ pool)
    (positive : p ∈ small) (negative : n ∈ small) (excluded : z ∈ small)
    (disjoint : ∀ x ∈ p, x ∉ n) (labels : ∀ b ∈ n, IsLabel b) :
    ∃ a ∈ atoms pool, (∀ b ∈ p, Incidence a b) ∧ (∀ b ∈ n, ¬Incidence a b) ∧ a ∉ z := by
  refine ⟨freshAtom p n z, (mem_atoms pool _).mpr
    ⟨included _ (freshAtom_in closed positive negative excluded), freshAtom_isAtom p n z⟩,
    fun _ member => freshAtom_positive member, fun b member => ?_, freshAtom_outside order p n z⟩
  exact freshAtom_negative order disjoint (labels b member) member

theorem generic_label {order : DefinableGlobalWellOrder V} {small pool r s p n z : V}
    (closed : ClosedPool order small) (included : small ⊆ pool)
    (reservoir : r ∈ small) (slot : s ∈ small)
    (positive : p ∈ small) (negative : n ∈ small) (excluded : z ∈ small)
    (disjoint : ∀ x ∈ p, x ∉ n) (atoms : ∀ a ∈ n, IsAtom a) :
    ∃ b ∈ labels pool, Pool.reservoir b = r ∧ Pool.slot b = s ∧
      (∀ a ∈ p, Incidence a b) ∧ (∀ a ∈ n, ¬Incidence a b) ∧ b ∉ z := by
  refine ⟨freshLabel r s p n z, (mem_labels pool _).mpr
    ⟨included _ (freshLabel_in closed reservoir slot positive negative excluded), freshLabel_isLabel r s p n z⟩,
    reservoir_code .., slot_code .., fun _ member => freshLabel_positive member,
    fun a member => ?_, freshLabel_outside order r s p n z⟩
  exact freshLabel_negative order disjoint (atoms a member) member

theorem different_neighbourhoods {order : DefinableGlobalWellOrder V} {pool b c : V}
    (closed : ClosedPool order pool) (first : b ∈ labels pool) (second : c ∈ labels pool) (different : b ≠ c) :
    ∃ a ∈ atoms pool, Incidence a b ∧ ¬Incidence a c := by
  have bIn := ((mem_labels pool b).mp first).1
  have cInfo := (mem_labels pool c).mp second
  obtain ⟨a, aIn, positive, negative, _⟩ := generic_atom closed (subset_refl _)
    (closed.singleton bIn) (closed.singleton cInfo.1) closed.empty
    (fun x hx hc => different ((mem_singleton_iff.mp hx).symm.trans (mem_singleton_iff.mp hc)))
    (fun x hx => (mem_singleton_iff.mp hx).symm ▸ cInfo.2)
  exact ⟨a, aIn, positive b (mem_singleton_iff.mpr rfl), negative c (mem_singleton_iff.mpr rfl)⟩

theorem labels_extensional {order : DefinableGlobalWellOrder V} {pool b c : V}
    (closed : ClosedPool order pool) (first : b ∈ labels pool) (second : c ∈ labels pool)
    (same : ∀ a ∈ atoms pool, Incidence a b ↔ Incidence a c) : b = c := by
  classical
  by_contra different
  obtain ⟨a, aIn, left, right⟩ := different_neighbourhoods closed first second different
  exact right ((same a aIn).mp left)

end OpenTuring.SetTheory.Supported.Pool
