module
public import OpenTuring.SetTheory.Supported.RigidityCommonSupports
import Mathlib.Tactic.FinCases

/-! Rigidity descent through consecutive frames of one represented
chain. Only the five fixed local offsets are external data; the number
of graphs and sets is an arbitrary internal natural number. -/
@[expose] public section
namespace OpenTuring.SetTheory.Supported
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.Actions
open OpenTuring.OmegaInterpretation (omega_succ_lt_succ)

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

noncomputable def indexSuccessor : Nat → V → V
  | 0,index => index
  | n+1,index => succ (indexSuccessor n index)

theorem indexSuccessor_defined (amount : Nat) : ℒₛₑₜ-function₁[V] (indexSuccessor amount) := by
  induction amount with
  | zero => exact Language.DefinableFunction.projection 0
  | succ n previous =>
    exact Language.DefinableFunction₁.comp (F := succ) previous

theorem indexSuccessor_natural (amount : Nat) {index : V} (natural : index ∈ (ω : V)) :
    indexSuccessor amount index ∈ (ω : V) := by
  induction amount with
  | zero => exact natural
  | succ n previous => exact ω_succ_closed previous

theorem indexSuccessor_mem (amount : Nat) {first second : V}
    (firstNatural : first ∈ (ω : V)) (secondNatural : second ∈ (ω : V)) (before : first ∈ second) :
    indexSuccessor amount first ∈ indexSuccessor amount second := by
  induction amount with
  | zero => exact before
  | succ n previous =>
    exact omega_succ_lt_succ _ _ (indexSuccessor_natural n firstNatural) (indexSuccessor_natural n secondNatural) previous

noncomputable def consecutiveWindow (index : V) (slot : Fin 5) : V := indexSuccessor (4-slot.val) index

theorem consecutiveWindow_defined (slot : Fin 5) : ℒₛₑₜ-function₁[V] (fun index => consecutiveWindow index slot) :=
  indexSuccessor_defined (4-slot.val)

theorem consecutiveWindow_adjacent (index : V) (slot : Fin 4) :
    consecutiveWindow index slot.castSucc = succ (consecutiveWindow index slot.succ) := by
  fin_cases slot <;> rfl

theorem consecutiveWindow_available {last index : V} (natural : last ∈ (ω : V)) (inside : index ∈ last)
    (slot : Fin 5) : consecutiveWindow index slot ∈ succ (indexSuccessor 3 last) := by
  have indexNatural := IsTransitive.ω.mem_trans inside natural
  fin_cases slot
  · exact indexSuccessor_mem 4 indexNatural natural inside
  · exact mem_succ_iff.mpr (.inr (indexSuccessor_mem 3 indexNatural natural inside))
  · exact mem_succ_iff.mpr (.inr (mem_succ_iff.mpr (.inr (indexSuccessor_mem 2 indexNatural natural inside))))
  · exact mem_succ_iff.mpr (.inr (mem_succ_iff.mpr (.inr (mem_succ_iff.mpr (.inr
      (indexSuccessor_mem 1 indexNatural natural inside))))))
  · exact mem_succ_iff.mpr (.inr (mem_succ_iff.mpr (.inr (mem_succ_iff.mpr (.inr
      (mem_succ_iff.mpr (.inr inside)))))))

namespace Tower
variable {order : DefinableGlobalWellOrder V} (ladder : ClosedLadder order) (top : Ordinal V)

theorem consecutive_marked_support_descent {levels last : V}
    (chain : LevelChain (pool ladder top) levels (indexSuccessor 3 last))
    (natural : last ∈ (ω : V))
    (bounded : ∀ j ∈ succ (indexSuccessor 3 last), znth levels j ∈ succ (top : V))
    (proper : ∀ j ∈ succ (indexSuccessor 3 last), znth levels j ≠ 0)
    (objects graphs : V → V) (objectsDefined : ℒₛₑₜ-function₁[V] objects) (graphsDefined : ℒₛₑₜ-function₁[V] graphs)
    (objectsTyped : ∀ i ∈ succ last, objects i ∈ value (types ladder top) (znth levels (indexSuccessor 2 i)))
    (graphsTyped : ∀ i ∈ last, graphs i ∈ value (types ladder top) (znth levels i))
    (total : ∀ i ∈ last, ∀ source ∈ objectExtension (pool ladder top) (books ladder top) (decoders ladder top)
        (objects i) (znth levels (indexSuccessor 3 i)),
      ∃ target ∈ objectExtension (pool ladder top) (books ladder top) (decoders ladder top)
        (objects (succ i)) (znth levels (indexSuccessor 3 (succ i))),
        SingletonGraphEdge ladder top (fun slot => znth levels (consecutiveWindow i slot)) (graphs i) source target)
    (unique : ∀ i ∈ last, ∀ first second partner,
      RestrictedSingletonGraphEdge ladder top (fun slot => znth levels (consecutiveWindow i slot))
        (graphs i) (objects i) (objects (succ i)) first partner →
      RestrictedSingletonGraphEdge ladder top (fun slot => znth levels (consecutiveWindow i slot))
        (graphs i) (objects i) (objects (succ i)) second partner → first = second) :
    ∃ frame, ClosedTokens (pool ladder top) (books ladder top) (znth levels 0) frame ∧
      InternallyFinite frame ∧
      ∀ i ∈ succ last, ∀ object ∈ objectExtension (pool ladder top) (books ladder top) (decoders ladder top)
          (objects i) (znth levels (indexSuccessor 3 i)),
        ∃ marked, MarkedFiniteSupport (pool ladder top) (books ladder top) (znth levels 0)
          (znth levels (indexSuccessor 2 last)) marked ∧
          Supports (automorphisms (pool ladder top) (books ladder top) (znth levels 0))
            (fun graph => chainAction ladder top levels (indexSuccessor 3 i) graph object = object) (frame ∪ marked) := by
  have targetTyped : ∀ i ∈ last, objects (succ i) ∈ value (types ladder top) (znth levels (consecutiveWindow i 1)) := by
    intro i inside
    exact objectsTyped (succ i) (omega_succ_lt_succ i last
      (IsTransitive.ω.mem_trans inside natural) natural inside)
  exact singleton_graph_descent_with_common_frame ladder top chain natural bounded proper
    (indexSuccessor 3) objects graphs (indexSuccessor_defined 3) objectsDefined graphsDefined rfl
    (objectsTyped last (mem_succ_self last)) consecutiveWindow consecutiveWindow_defined
    (fun i inside slot => consecutiveWindow_available natural inside slot)
    (fun i _ slot => consecutiveWindow_adjacent i slot) (fun _ _ => rfl) (fun _ _ => rfl)
    graphsTyped (fun i inside => objectsTyped i (mem_succ_iff.mpr (.inr inside))) targetTyped total unique

end Tower
end OpenTuring.SetTheory.Supported
