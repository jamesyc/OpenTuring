module
public import OpenTuring.SetTheory.Supported.FourLevelFrames

/-! Fixed finite vectors as represented level chains, and the uniform
five-argument code of a four-level frame and its selected set object. -/
@[expose] public section
namespace OpenTuring.SetTheory.Supported
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.Actions
open OpenTuring.OmegaInterpretation

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem vector_level_read {n : Nat} (levels : Fin n → V) (i : Fin n) :
    znth (vecToSeq levels) (i.val : V) = levels i :=
  (vecToSeq_seq levels).znth_eq_of_mem (mem_vectoSeq levels i)

theorem LevelChain.of_vector {pool : V} {n : Nat} (levels : Fin (n + 1) → V)
    (indices : ∀ i, IsOrdinal (levels i) ∧ levels i ∈ pool)
    (descends : ∀ i : Fin n, levels i.succ ∈ levels i.castSucc) :
    LevelChain pool (vecToSeq levels) (n : V) where
  sequence := vecToSeq_seq levels
  length := (lh_vecToSeq levels).trans (num_succ_def n)
  natural := ofNat_mem_ω n
  indices i inside := by
    obtain ⟨j, rfl⟩ := mem_ofNat_iff.mp (show i ∈ ((n + 1 : Nat) : V) from inside)
    rw [vector_level_read]
    exact indices j
  descends i inside := by
    obtain ⟨j, rfl⟩ := mem_ofNat_iff.mp inside
    change znth (vecToSeq levels) (j.succ.val : V) ∈ znth (vecToSeq levels) (j.castSucc.val : V)
    rw [vector_level_read, vector_level_read]
    exact descends j

namespace Tower.FourLevelFrame
variable {order : DefinableGlobalWellOrder V} (ladder : ClosedLadder order) (top : Ordinal V)

noncomputable def encode (levels : Fin 4 → V) (object : V) : V := ⟨vecToSeq levels, object⟩ₖ

noncomputable def make (highest upper lower lowest object : V) : V :=
  encode ![highest, upper, lower, lowest] object

theorem make_defined : Language.DefinableFunction₅ ℒₛₑₜ (make : V → V → V → V → V → V) := by
  have same (highest upper lower lowest object : V) :
      make highest upper lower lowest object =
        (⟨((((∅ : V) ⁀' highest) ⁀' upper) ⁀' lower) ⁀' lowest, object⟩ₖ : V) := rfl
  simp only [Language.DefinableFunction₅, same]
  definability

@[simp] theorem levels_encode (levels : Fin 4 → V) (object : V) :
    kpair.π₁ (encode levels object) = vecToSeq levels := by simp only [encode, kpair.π₁_kpair]

@[simp] theorem object_encode (levels : Fin 4 → V) (object : V) :
    kpair.π₂ (encode levels object) = object := by simp only [encode, kpair.π₂_kpair]

theorem valid_encode (levels : Fin 4 → V) (object : V)
    (bounded : ∀ i, levels i ∈ succ (top : V)) (proper : ∀ i, levels i ≠ 0)
    (descends : ∀ i : Fin 3, levels i.succ ∈ levels i.castSucc)
    (typed : object ∈ value (types ladder top) (levels 2)) :
    Valid ladder top (encode levels object) := by
  have validChain := LevelChain.of_vector levels
    (fun i => ⟨top.succ.ordinal.of_mem (bounded i), index_in_pool ladder top (bounded i)⟩) descends
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [levels_encode]
    convert validChain using 1
  · intro i inside
    obtain ⟨j, rfl⟩ := mem_ofNat_iff.mp (show i ∈ (4 : V) from inside)
    rw [levels_encode, vector_level_read]
    exact bounded j
  · intro i inside
    obtain ⟨j, rfl⟩ := mem_ofNat_iff.mp (show i ∈ (4 : V) from inside)
    rw [levels_encode, vector_level_read]
    exact proper j
  · rw [levels_encode, object_encode]
    have atTwo : znth (vecToSeq levels) (2 : V) = levels 2 := by
      convert vector_level_read levels (2 : Fin 4) using 1
      rfl
    rw [atTwo]
    exact typed

end Tower.FourLevelFrame
end OpenTuring.SetTheory.Supported
