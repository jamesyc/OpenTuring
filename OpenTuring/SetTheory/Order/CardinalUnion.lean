module
public import OpenTuring.SetTheory.Order.GlobalSelection
public import OpenTuring.SetTheory.Order.InfiniteSquare

/-! Uniform cardinal bounds on represented unions.  Least-witness
selection is performed by the supplied definable global order. -/
@[expose] public section

namespace OpenTuring.SetTheory.Order.DefinableGlobalWellOrder

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Graphs

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable (order : DefinableGlobalWellOrder V)

include order in
theorem range_cardLE_domain {f A B : V} (function : f ∈ B ^ A) : range f ≤# A := by
  let R (y x : V) := x ∈ A ∧ (⟨x, y⟩ₖ : V) ∈ f
  have defined : ℒₛₑₜ-relation[V] R := by unfold R; definability
  let pick := order.select R defined
  have pickDef : ℒₛₑₜ-function₁[V] pick := order.select_defined defined
  have reads (y : V) (hy : y ∈ range f) : R y (pick y) := by
    obtain ⟨x, edge⟩ := mem_range_iff.mp hy
    exact order.select_spec defined y ⟨x, (mem_of_mem_functions function edge).1, edge⟩
  apply cardLE_of_definable pick pickDef
  · exact fun y hy => (reads y hy).1
  · intro y hy z hz same
    let _ := IsFunction.of_mem function
    exact IsFunction.unique (same ▸ (reads y hy).2) (reads z hz).2

include order in
theorem union_cardLE_square {family k : V} (familyBound : family ≤# k)
    (memberBound : ∀ A ∈ family, A ≤# k) : (⋃ˢ family) ≤# (k ×ˢ k) := by
  obtain ⟨index, indexFn, indexInj⟩ := familyBound
  let R (A f : V) := f ∈ k ^ A ∧ Injective f
  have graphDef : ℒₛₑₜ-relation[V] R := by unfold R; definability
  let chart := order.select R graphDef
  have chartDef : ℒₛₑₜ-function₁[V] chart := order.select_defined graphDef
  have chartSpec (A : V) (hA : A ∈ family) : R A (chart A) :=
    order.select_spec graphDef A (memberBound A hA)
  let T (x A : V) := A ∈ family ∧ x ∈ A
  have parentDef : ℒₛₑₜ-relation[V] T := by unfold T; definability
  let parent := order.select T parentDef
  have parentDefined : ℒₛₑₜ-function₁[V] parent := order.select_defined parentDef
  have parentSpec (x : V) (hx : x ∈ ⋃ˢ family) : T x (parent x) :=
    order.select_spec parentDef x (mem_sUnion_iff.mp hx)
  let code (x : V) := (⟨value index (parent x), value (chart (parent x)) x⟩ₖ : V)
  have codeDef : ℒₛₑₜ-function₁[V] code := by unfold code; definability
  apply cardLE_of_definable code codeDef
  · intro x hx
    obtain ⟨parentIn, xIn⟩ := parentSpec x hx
    have first := (mem_of_mem_functions indexFn (function_value_entry indexFn parentIn)).2
    have second := (mem_of_mem_functions (chartSpec (parent x) parentIn).1
      (function_value_entry (chartSpec (parent x) parentIn).1 xIn)).2
    exact mem_prod_iff.mpr ⟨_, first, _, second, rfl⟩
  · intro x hx y hy same
    obtain ⟨parentX, xIn⟩ := parentSpec x hx
    obtain ⟨parentY, yIn⟩ := parentSpec y hy
    obtain ⟨indexSame, pointSame⟩ := kpair_inj same
    have parents : parent x = parent y := indexInj _ _ _
      (indexSame ▸ function_value_entry indexFn parentX) (function_value_entry indexFn parentY)
    have first := function_value_entry (chartSpec (parent x) parentX).1 xIn
    have second := function_value_entry (chartSpec (parent y) parentY).1 yIn
    exact (chartSpec (parent y) parentY).2 x y _
      (pointSame ▸ (parents ▸ first)) second

include order in
theorem union_cardLE {family k : V} (ordinal : IsOrdinal k) (infinite : (ω : V) ⊆ k)
    (familyBound : family ≤# k) (memberBound : ∀ A ∈ family, A ≤# k) :
    (⋃ˢ family) ≤# k :=
  (order.union_cardLE_square familyBound memberBound).trans (infinite_ordinal_square ordinal infinite).le

include order in
theorem binaryUnion_cardLE {A B k : V} (ordinal : IsOrdinal k) (infinite : (ω : V) ⊆ k)
    (first : A ≤# k) (second : B ≤# k) : (A ∪ B) ≤# k := by
  have pairFinite : InternallyFinite ({A, B} : V) := by
    have finite := ((InternallyFinite.empty (V := V)).insert B).insert A
    have shape : insert A (insert B (∅ : V)) = ({A, B} : V) := by ext; simp
    exact shape ▸ finite
  obtain ⟨n, nNat, pairBound⟩ := pairFinite
  have naturalIn : n ⊆ (ω : V) := (IsTransitive.ω (V := V)).transitive n nNat
  have unionBound := order.union_cardLE ordinal infinite
    (pairBound.trans (cardLE_of_subset (subset_trans naturalIn infinite)))
    (fun X hX => by
      rcases (show X = A ∨ X = B by simpa using hX) with rfl | rfl
      · exact first
      · exact second)
  simpa using unionBound

end OpenTuring.SetTheory.Order.DefinableGlobalWellOrder
