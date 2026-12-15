module
public import OpenTuring.SetTheory.Supported.FiniteTypeChains
public import OpenTuring.SetTheory.Supported.TowerSingletons

/-! A definable injection from any sort of a fixed finite type chain to
its top sort. The map iterates the actual singleton objects along exactly
that chain, so it intertwines the suffix derivatives with the top action. -/
@[expose] public section
namespace OpenTuring.SetTheory.Supported
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.Actions

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

noncomputable def chainRaise : {n : Nat} → (Fin (n + 1) → V) → Fin (n + 1) → V → V
  | 0, _, _, object => object
  | n + 1, levels, sort, object =>
      Fin.snoc (α := fun _ => V) (fun i => singletonObject (levels (Fin.last n).castSucc)
        (chainRaise (fun j => levels j.castSucc) i object)) object sort

@[simp] theorem chainRaise_last {n : Nat} (levels : Fin (n + 1) → V) (object : V) :
    chainRaise levels (Fin.last n) object = object := by
  cases n <;> simp [chainRaise]

@[simp] theorem chainRaise_castSucc {n : Nat} (levels : Fin (n + 2) → V)
    (sort : Fin (n + 1)) (object : V) :
    chainRaise levels sort.castSucc object = singletonObject (levels (Fin.last n).castSucc)
      (chainRaise (fun i => levels i.castSucc) sort object) := by
  simp [chainRaise]

theorem chainRaise_defined {n : Nat} (levels : Fin (n + 1) → V) (sort : Fin (n + 1)) :
    ℒₛₑₜ-function₁[V] (chainRaise levels sort) := by
  induction n with
  | zero => exact Language.DefinableFunction.projection (0 : Fin 1)
  | succ n induction =>
    cases sort using Fin.lastCases with
    | last =>
      simpa only [Language.DefinableFunction₁, chainRaise_last] using
        (Language.DefinableFunction.projection (L := ℒₛₑₜ) (M := V) (0 : Fin 1))
    | cast sort =>
      have lower := induction (fun i => levels i.castSucc) sort
      have composed := Language.DefinableFunction₁.comp
        (F := singletonObject (levels (Fin.last n).castSucc))
        (hF := singletonObject_at_defined (levels (Fin.last n).castSucc)) lower
      simpa only [Language.DefinableFunction₁, chainRaise_castSucc] using composed

theorem chainRaise_injective {n : Nat} (levels : Fin (n + 1) → V) (sort : Fin (n + 1)) :
    Function.Injective (chainRaise levels sort) := by
  induction n with
  | zero => exact fun _ _ equal => equal
  | succ n induction =>
    cases sort using Fin.lastCases with
    | last => exact fun _ _ equal => by simpa only [chainRaise_last] using equal
    | cast sort =>
      intro first second equal
      rw [chainRaise_castSucc, chainRaise_castSucc] at equal
      exact induction (fun i => levels i.castSucc) sort (singletonObject_injective equal)

namespace Tower
variable {order : DefinableGlobalWellOrder V} (ladder : ClosedLadder order) (top : Ordinal V)

theorem chainRaise_mem {n : Nat} (levels : Fin (n + 1) → V)
    (bounded : ∀ i, levels i ∈ succ (top : V)) (proper : ∀ i, levels i ≠ 0)
    (increases : ∀ i : Fin n, levels i.castSucc ∈ levels i.succ)
    (sort : Fin (n + 1)) {object : V} (member : object ∈ value (types ladder top) (levels sort)) :
    chainRaise levels sort object ∈ value (types ladder top) (levels (Fin.last n)) := by
  induction n with
  | zero => simpa only [chainRaise, Fin.fin_one_eq_zero] using member
  | succ n induction =>
    cases sort using Fin.lastCases with
    | last => simpa only [chainRaise_last] using member
    | cast sort =>
      rw [chainRaise_castSucc]
      exact singleton_mem ladder top (bounded (Fin.last (n + 1))) (proper (Fin.last n).castSucc)
        (increases (Fin.last n))
        (induction (fun i => levels i.castSucc) (fun i => bounded i.castSucc)
          (fun i => proper i.castSucc) (fun i => increases i.castSucc) sort member)

theorem chainRaise_action_entry {n : Nat} (levels : Fin (n + 1) → V)
    (bounded : ∀ i, levels i ∈ succ (top : V)) (proper : ∀ i, levels i ≠ 0)
    (increases : ∀ i : Fin n, levels i.castSucc ∈ levels i.succ)
    (sort : Fin (n + 1)) {graph source target : V}
    (graphIn : graph ∈ automorphisms (pool ladder top) (books ladder top) (levels (Fin.last n)))
    (sourceIn : source ∈ value (types ladder top) (levels sort))
    (edge : (⟨source, target⟩ₖ : V) ∈ value (value (actions ladder top) (levels sort))
      (chainTokenMaps (pool ladder top) levels graph sort)) :
    (⟨chainRaise levels sort source, chainRaise levels sort target⟩ₖ : V) ∈
      value (value (actions ladder top) (levels (Fin.last n))) graph := by
  induction n generalizing graph with
  | zero =>
      rw [Fin.fin_one_eq_zero sort] at edge ⊢
      simpa only [chainRaise, chainTokenMaps, Fin.fin_one_eq_zero] using edge
  | succ n induction =>
    cases sort using Fin.lastCases with
    | last => simpa only [chainRaise_last, chainTokenMaps_last] using edge
    | cast sort =>
      have lowerGraph : derivative (pool ladder top) (levels (Fin.last n).castSucc)
          (levels (Fin.last (n + 1))) graph ∈
          automorphisms (pool ladder top) (books ladder top) (levels (Fin.last n).castSucc) :=
        (mem_automorphisms ..).mpr (((mem_automorphisms ..).mp graphIn).derivative
          (ladder.closed top) (index_in_pool ladder top (bounded (Fin.last (n + 1))))
          (top.succ.ordinal.of_mem (bounded (Fin.last (n + 1)))) (increases (Fin.last n)))
      rw [chainTokenMaps_castSucc] at edge
      have raised := induction (fun i => levels i.castSucc) (fun i => bounded i.castSucc)
        (fun i => proper i.castSucc) (fun i => increases i.castSucc) sort lowerGraph sourceIn edge
      rw [chainRaise_castSucc, chainRaise_castSucc]
      exact singleton_action_entry ladder top (bounded (Fin.last (n + 1)))
        (proper (Fin.last n).castSucc) (increases (Fin.last n)) graphIn
        (chainRaise_mem ladder top (fun i => levels i.castSucc) (fun i => bounded i.castSucc)
          (fun i => proper i.castSucc) (fun i => increases i.castSucc) sort sourceIn) raised

end Tower
end OpenTuring.SetTheory.Supported
