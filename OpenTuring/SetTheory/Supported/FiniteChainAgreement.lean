module
public import OpenTuring.SetTheory.Supported.FiniteTypeChains
public import OpenTuring.SetTheory.Supported.DerivativeChains

/-! Agreement of fixed finite sort chains with represented derivative
prefixes. Only the finitely many indices used in a formula are externally
enumerated; the containing represented chain can have any internal length. -/
@[expose] public section
namespace OpenTuring.SetTheory.Supported
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.Actions

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem chainTokenMaps_derivativeChain (pool levels graph : V) {n : Nat}
    (indices : Fin (n + 1) → V)
    (initial : indices (Fin.last n) = 0)
    (natural : ∀ i, indices i ∈ (ω : V))
    (adjacent : ∀ i : Fin n, indices i.castSucc = succ (indices i.succ)) :
    ∀ i, chainTokenMaps pool (fun j => znth levels (indices j)) graph i =
      derivativeChain pool levels graph (indices i) := by
  intro i
  induction i using Fin.reverseInduction with
  | last => simp only [chainTokenMaps_last, initial, derivativeChain_zero]
  | cast i previous =>
    rw [chainTokenMaps_adjacent pool _ graph i.castSucc i.succ rfl, previous]
    rw [adjacent i, derivativeChain_succ pool levels graph (natural i.succ)]

noncomputable def prefixIndices (n : Nat) (i : Fin (n + 1)) : V := (i.rev.val : V)

@[simp] theorem prefixIndices_last (n : Nat) :
    prefixIndices (V := V) n (Fin.last n) = 0 := by
  simp [prefixIndices]

@[simp] theorem prefixIndices_zero (n : Nat) :
    prefixIndices (V := V) n 0 = (n : V) := by
  simp [prefixIndices]

theorem prefixIndices_natural (n : Nat) (i : Fin (n + 1)) :
    prefixIndices (V := V) n i ∈ (ω : V) := ofNat_mem_ω _

theorem prefixIndices_adjacent {n : Nat} (i : Fin n) :
    prefixIndices (V := V) n i.castSucc = succ (prefixIndices n i.succ) := by
  change (i.castSucc.rev.val : V) = succ (i.succ.rev.val : V)
  rw [← num_succ_def]
  have same : i.castSucc.rev.val = i.succ.rev.val + 1 := by
    simp only [Fin.val_rev, Fin.val_castSucc, Fin.val_succ]
    omega
  exact congrArg (SetTheory.ofNat : Nat → V) same

noncomputable def prefixLevels (levels : V) (n : Nat) : Fin (n + 1) → V :=
  fun i => znth levels (prefixIndices n i)

@[simp] theorem prefixLevels_last (levels : V) (n : Nat) :
    prefixLevels levels n (Fin.last n) = znth levels 0 := by
  simp only [prefixLevels, prefixIndices_last]

@[simp] theorem prefixLevels_zero (levels : V) (n : Nat) :
    prefixLevels levels n 0 = znth levels (n : V) := by
  simp only [prefixLevels, prefixIndices_zero]

theorem chainTokenMaps_prefixLevels (pool levels graph : V) (n : Nat) (i : Fin (n + 1)) :
    chainTokenMaps pool (prefixLevels levels n) graph i =
      derivativeChain pool levels graph (prefixIndices n i) :=
  chainTokenMaps_derivativeChain pool levels graph (prefixIndices n) (prefixIndices_last n)
    (prefixIndices_natural n) (fun i => prefixIndices_adjacent i) i

theorem prefixLevels_four (levels : V) :
    prefixLevels levels 3 = ![znth levels 3, znth levels 2, znth levels 1, znth levels 0] := by
  apply funext
  simp [Fin.forall_fin_succ, prefixLevels, prefixIndices]

end OpenTuring.SetTheory.Supported
