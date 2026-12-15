module
public import OpenTuring.SetTheory.Supported.FourLevelFrameCoding
public import OpenTuring.SetTheory.Supported.TypedLowering

/-! Agreement between ascending finite sort vectors and the represented
descending chains used by the support construction. Both descriptions
retain every intermediate derivative. -/
@[expose] public section
namespace OpenTuring.SetTheory.Supported
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem chainTokenMaps_tail (pool : V) {n : Nat} (levels : Fin (n+2) → V)
    (graph : V) (i : Fin (n+1)) :
    chainTokenMaps pool levels graph i.succ =
      chainTokenMaps pool (fun j => levels j.succ) graph i := by
  induction n generalizing graph with
  | zero => rw [Fin.fin_one_eq_zero i]; rfl
  | succ n ih =>
    cases i using Fin.lastCases with
    | last => simp
    | cast i =>
      change chainTokenMaps pool levels graph i.succ.castSucc = _
      rw [chainTokenMaps_castSucc,chainTokenMaps_castSucc]
      exact ih (fun j => levels j.castSucc) _ i

theorem prefixLevels_reverse_vector {n : Nat} (levels : Fin (n+1) → V) :
    prefixLevels (vecToSeq (fun i => levels i.rev)) n = levels := by
  funext i
  change znth (vecToSeq (fun i => levels i.rev)) (i.rev.val : V) = levels i
  rw [vector_level_read,Fin.rev_rev]

theorem chainTokenMaps_reverse_vector (pool : V) {n : Nat}
    (levels : Fin (n+1) → V) (graph : V) (i : Fin (n+1)) :
    chainTokenMaps pool levels graph i =
      derivativeChain pool (vecToSeq (fun i => levels i.rev)) graph (i.rev.val : V) := by
  simpa only [prefixLevels_reverse_vector,prefixIndices] using
    chainTokenMaps_prefixLevels pool (vecToSeq (fun i => levels i.rev)) graph n i

namespace Tower
variable {order : DefinableGlobalWellOrder V} (ladder : ClosedLadder order) (top : Ordinal V)

theorem chainObjectMaps_tail {n : Nat} (levels : Fin (n+2) → V)
    (graph : V) (i : Fin (n+1)) :
    chainObjectMaps ladder top levels graph i.succ =
      chainObjectMaps ladder top (fun j => levels j.succ) graph i := by
  unfold chainObjectMaps
  rw [chainTokenMaps_tail]

theorem chainObjectMaps_prefix {n : Nat} (levels : Fin (n+2) → V)
    (graph : V) (i : Fin (n+1)) :
    chainObjectMaps ladder top levels graph i.castSucc =
      chainObjectMaps ladder top (fun j => levels j.castSucc)
        (derivative (pool ladder top) (levels (Fin.last n).castSucc) (levels (Fin.last (n+1))) graph) i := by
  unfold chainObjectMaps
  rw [chainTokenMaps_castSucc]

theorem chainAction_reverse_vector {n : Nat} (levels : Fin (n+1) → V)
    (graph object : V) (i : Fin (n+1)) :
    chainAction ladder top (vecToSeq (fun i => levels i.rev)) (i.rev.val : V) graph object =
      preobjectAct (maps ladder top (levels i)) (chainTokenMaps (pool ladder top) levels graph i) object := by
  unfold chainAction
  rw [vector_level_read,Fin.rev_rev,←chainTokenMaps_reverse_vector]

end Tower
end OpenTuring.SetTheory.Supported
