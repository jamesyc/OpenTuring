module
public import OpenTuring.SetTheory.Supported.TypedSupports

/-! Suffix derivatives for the fixed finite sort list of an ordinary
formula. Each map is an actual represented derivative graph. Parameter
supports are raised step by step through the same suffix, preserving the
distinction from a direct derivative to a non-adjacent level. -/
@[expose] public section
namespace OpenTuring.SetTheory.Supported
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.Actions

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

structure ProperTypeChain (pool : V) {n : Nat} (levels : Fin (n + 1) → V) : Prop where
  indices : ∀ i, levels i ∈ pool ∧ IsOrdinal (levels i) ∧ levels i ≠ 0
  increases : ∀ i : Fin n, levels i.castSucc ∈ levels i.succ

theorem ProperTypeChain.prefix {pool : V} {n : Nat} {levels : Fin (n + 2) → V}
    (chain : ProperTypeChain pool levels) : ProperTypeChain pool (fun i : Fin (n + 1) => levels i.castSucc) where
  indices i := chain.indices i.castSucc
  increases i := chain.increases i.castSucc

theorem ProperTypeChain.next {pool : V} {n : Nat} {levels : Fin (n + 1) → V}
    (chain : ProperTypeChain pool levels) {lower upper : Fin (n + 1)}
    (next : NextSort lower upper) : levels lower ∈ levels upper := by
  have lowerBound : lower.val < n := by
    have := upper.isLt
    unfold NextSort at next
    omega
  let index : Fin n := ⟨lower.val, lowerBound⟩
  have first : index.castSucc = lower := Fin.ext rfl
  have second : index.succ = upper := Fin.ext next
  simpa only [first,second] using chain.increases index

noncomputable def chainTokenMaps (pool : V) : {n : Nat} → (Fin (n + 1) → V) → V → Fin (n + 1) → V
  | 0, _, graph => fun _ => graph
  | n + 1, levels, graph =>
      Fin.snoc
        (chainTokenMaps pool (fun i => levels i.castSucc)
          (derivative pool (levels (Fin.last n).castSucc) (levels (Fin.last (n+1))) graph)) graph

@[simp] theorem chainTokenMaps_last (pool : V) {n : Nat} (levels : Fin (n + 1) → V) (graph : V) :
    chainTokenMaps pool levels graph (Fin.last n) = graph := by
  cases n <;> simp [chainTokenMaps]

@[simp] theorem chainTokenMaps_castSucc (pool : V) {n : Nat} (levels : Fin (n + 2) → V)
    (graph : V) (i : Fin (n + 1)) :
    chainTokenMaps pool levels graph i.castSucc =
      chainTokenMaps pool (fun i => levels i.castSucc)
        (derivative pool (levels (Fin.last n).castSucc) (levels (Fin.last (n+1))) graph) i := by
  simp [chainTokenMaps]

theorem chainTokenMaps_adjacent (pool : V) {n : Nat} (levels : Fin (n + 1) → V) (graph : V)
    (lower upper : Fin (n + 1)) (next : NextSort lower upper) :
    chainTokenMaps pool levels graph lower =
      derivative pool (levels lower) (levels upper) (chainTokenMaps pool levels graph upper) := by
  induction n generalizing graph with
  | zero => have := lower.isLt; have := upper.isLt; unfold NextSort at next; omega
  | succ n ih =>
    cases upper using Fin.lastCases with
    | last =>
      have same : lower = (Fin.last n).castSucc := by
        apply Fin.ext
        unfold NextSort at next
        simp only [Fin.val_last, Fin.val_castSucc] at next ⊢
        omega
      rw [same,chainTokenMaps_last,chainTokenMaps_castSucc,chainTokenMaps_last]
    | cast upper =>
      cases lower using Fin.lastCases with
      | last => have := upper.isLt; unfold NextSort at next; simp only [Fin.val_last,Fin.val_castSucc] at next; omega
      | cast lower =>
        rw [chainTokenMaps_castSucc,chainTokenMaps_castSucc]
        exact ih _ _ lower upper next

theorem ProperTypeChain.token_maps {order : DefinableGlobalWellOrder V}
    {pool books : V} {n : Nat} {levels : Fin (n + 1) → V}
    (chain : ProperTypeChain pool levels) (closed : ClosedPool order pool)
    {graph : V} (graphIn : graph ∈ automorphisms pool books (levels (Fin.last n))) :
    ∀ i, chainTokenMaps pool levels graph i ∈ automorphisms pool books (levels i) := by
  induction n generalizing graph with
  | zero => intro i; rw [Fin.fin_one_eq_zero i]; exact graphIn
  | succ n ih =>
    have derivativeIn : derivative pool (levels (Fin.last n).castSucc) (levels (Fin.last (n+1))) graph ∈
        automorphisms pool books (levels (Fin.last n).castSucc) :=
      (mem_automorphisms ..).mpr (((mem_automorphisms ..).mp graphIn).derivative closed
        (chain.indices (Fin.last (n+1))).1 (chain.indices (Fin.last (n+1))).2.1
        (chain.increases (Fin.last n)))
    intro i
    cases i using Fin.lastCases with
    | last => simpa only [chainTokenMaps_last] using graphIn
    | cast i =>
      rw [chainTokenMaps_castSucc]
      exact ih chain.prefix derivativeIn i

theorem ProperTypeChain.raise_support {order : DefinableGlobalWellOrder V}
    {pool books : V} {n : Nat} {levels : Fin (n + 1) → V}
    (chain : ProperTypeChain pool levels) (closed : ClosedPool order pool)
    (i : Fin (n + 1)) {H : V → Prop} {points : V}
    (finite : InternallyFinite points) (typed : points ⊆ tokens pool (levels i))
    (supported : Supports (automorphisms pool books (levels i)) H points) :
    ∃ support, InternallyFinite support ∧ support ⊆ tokens pool (levels (Fin.last n)) ∧
      Supports (automorphisms pool books (levels (Fin.last n)))
        (fun graph => H (chainTokenMaps pool levels graph i)) support := by
  induction n with
  | zero =>
    rw [Fin.fin_one_eq_zero i] at typed supported ⊢
    exact ⟨points,finite,typed,supported⟩
  | succ n ih =>
    cases i using Fin.lastCases with
    | last =>
      refine ⟨points,finite,typed,?_⟩
      simpa only [chainTokenMaps_last] using supported
    | cast i =>
      obtain ⟨support,supportFinite,supportTyped,supports⟩ := ih chain.prefix i typed supported
      refine ⟨raiseSupport pool (levels (Fin.last n).castSucc) (levels (Fin.last (n+1))) support,
        raiseSupport_finite closed (chain.indices (Fin.last (n+1))).1 (chain.indices (Fin.last (n+1))).2.1
          (chain.increases (Fin.last n)) supportFinite supportTyped,
        raiseSupport_typed closed (chain.indices (Fin.last (n+1))).1 (chain.indices (Fin.last (n+1))).2.1
          (chain.increases (Fin.last n)),?_⟩
      simpa only [chainTokenMaps_castSucc] using
        supports_raise closed (chain.indices (Fin.last (n+1))).1 (chain.indices (Fin.last (n+1))).2.1
          (chain.increases (Fin.last n)) supportTyped supports

end OpenTuring.SetTheory.Supported
