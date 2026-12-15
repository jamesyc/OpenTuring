module
public import OpenTuring.SetTheory.Order.SquareOrder
public import OpenTuring.SetTheory.Order.OrdinalHilbert
public import OpenTuring.SetTheory.Order.FiniteSets

/-! Every internal infinite well-orderable cardinal absorbs its square.
The induction and all injection graphs are internal to the ZF model. -/
@[expose] public section

namespace OpenTuring.SetTheory.Order

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Collapse OpenTuring.SetTheory.Graphs

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem initial_square_of_smaller {k : V} (initial : IsInitialOrdinal k)
    (infinite : (ω : V) ⊆ k)
    (smaller : ∀ d ∈ k, ∃ e ∈ k, (d ×ˢ d) ≤# e) : (k ×ˢ k) ≤# k := by
  obtain ⟨founded, linear⟩ := square_well_order initial.1.toOrdinal (k ×ˢ k) (subset_refl _)
  obtain ⟨height, graph, collapse⟩ := ordinal_collapse_of_well_order (k ×ˢ k)
    SquareBefore squareBefore_defined founded linear
  have graphInj : Injective graph := fun p q z first second =>
    (collapse.reflects p q z z first second).1.mpr rfl
  rcases le_or_gt height initial.1.toOrdinal with bounded | tooLong
  · exact (show (k ×ˢ k) ≤# (height : V) from ⟨graph, collapse.function, graphInj⟩).trans
      (cardLE_of_subset bounded)
  · have kIn : k ∈ (height : V) := tooLong
    obtain ⟨q, qAt⟩ := mem_range_iff.mp (collapse.onto.symm ▸ kIn)
    have qIn : q ∈ k ×ˢ k := (mem_of_mem_functions collapse.function qAt).1
    obtain ⟨a, aIn, b, bIn, qPair⟩ := mem_prod_iff.mp qIn
    have shellIn : squareShell q ∈ k := by
      rw [qPair]
      exact squareShell_member aIn bIn
    let d := SetTheory.succ (squareShell q)
    have dIn : d ∈ k := initial.successor_below infinite shellIn
    obtain ⟨e, eIn, eBound⟩ := smaller d dIn
    let inverse := reverseChart (k ×ˢ k) (height : V) graph
    have inverseFn : inverse ∈ (k ×ˢ k) ^ (height : V) := collapse.reverseChart.1
    have hit (i : V) (iIn : i ∈ k) : (⟨value inverse i, i⟩ₖ : V) ∈ graph :=
      (collapse.reverseChart_mem_iff i _).mp (function_value_entry inverseFn
        (height.ordinal.transitive k kIn i iIn))
    have forbidden : k ≤# (d ×ˢ d) := by
      apply cardLE_of_definable (value inverse) (by definability)
      · intro i iIn
        have edge := hit i iIn
        exact square_predecessor_bound initial.1
          (mem_of_mem_functions collapse.function edge).1 qIn
          ((collapse.reflects (value inverse i) q i k edge qAt).2.mpr iIn)
      · intro i iIn j jIn same
        let _ := IsFunction.of_mem collapse.function
        exact IsFunction.unique (same ▸ hit i iIn) (hit j jIn)
    exact (initial.no_injection_below eIn (forbidden.trans eBound)).elim

theorem initialOrdinal_infinite_of_injection {a k : V}
    (initial : IsInitialOrdinal k) (infinite : (ω : V) ⊆ a) (bound : a ≤# k) :
    (ω : V) ⊆ k := by
  rcases initial.finite_or_infinite with finite | large
  · exact (omega_not_cardLE_nat finite ((cardLE_of_subset infinite).trans bound)).elim
  · exact large

theorem infinite_initial_square {k : V} (initial : IsInitialOrdinal k)
    (infinite : (ω : V) ⊆ k) : (k ×ˢ k) ≤# k := by
  let P (k : V) := IsInitialOrdinal k → (ω : V) ⊆ k → (k ×ˢ k) ≤# k
  have defined : ℒₛₑₜ-predicate[V] P := by
    let initialDef := isInitialOrdinal_defined (V := V)
    unfold P
    definability
  have all : ∀ k : Ordinal V, P k := by
    apply transfinite_induction P defined
    intro k previous kInitial kInfinite
    apply initial_square_of_smaller kInitial kInfinite
    intro d dIn
    have dOrd := k.ordinal.of_mem dIn
    rcases lt_or_ge dOrd.toOrdinal (Ordinal.ω (V := V)) with finite | dInfinite
    · obtain ⟨n, nNat, bound⟩ := InternallyFinite.natural_product finite finite
      exact ⟨n, kInfinite n nNat, bound⟩
    · obtain ⟨c, cInitial, same, cInD⟩ := initialOrdinal_of_ordinal dOrd.toOrdinal
      have cIn : c ∈ (k : V) := by
        rcases lt_or_eq_of_le (show cInitial.1.toOrdinal ≤ dOrd.toOrdinal from cInD) with
          before | same
        · exact k.ordinal.transitive d dIn c before
        · have equal : c = d := congrArg Ordinal.val same
          exact equal.symm ▸ dIn
      have cInfinite := initialOrdinal_infinite_of_injection cInitial dInfinite same.le
      exact ⟨c, cIn, (cardLE_prod same.le same.le).trans
        (previous cInitial.1.toOrdinal cIn cInitial cInfinite)⟩
  exact all initial.1.toOrdinal initial infinite

/-- The square comparison for every infinite model ordinal; no object-model
Choice principle is needed because these carriers are already well-orderable. -/
theorem infinite_ordinal_square {a : V} (ordinal : IsOrdinal a)
    (infinite : (ω : V) ⊆ a) : (a ×ˢ a) ≋ a := by
  obtain ⟨k, initial, same, _⟩ := initialOrdinal_of_ordinal ordinal.toOrdinal
  have kInfinite := initialOrdinal_infinite_of_injection initial infinite same.le
  exact ⟨(cardLE_prod same.le same.le).trans
      ((infinite_initial_square initial kInfinite).trans same.ge), cardLE_square a⟩

end OpenTuring.SetTheory.Order
