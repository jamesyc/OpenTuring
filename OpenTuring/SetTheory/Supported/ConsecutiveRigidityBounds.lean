module
public import OpenTuring.SetTheory.Supported.ConsecutiveRigidity
public import OpenTuring.SetTheory.Supported.FourLevelChainFrames
public import OpenTuring.SetTheory.Supported.IncreasingPlacementChains
public import OpenTuring.SetTheory.Coding.SetSequencePrepend

/-! Consecutive total injections, together with the actual local marker
exclusion, force the selected set support to fix every member and give
the successor-ladder cardinal bound. The frame is constructed internally. -/
@[expose] public section
namespace OpenTuring.SetTheory.Supported
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.Actions
open OpenTuring.SetTheory.Recursion OpenTuring.SetTheory.Coding.FormulaWords
open OpenTuring.OmegaInterpretation (arithmeticTranslation val_add_one)
open scoped FFL.FirstOrder.Arithmetic

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
local notation "N" => arithmeticTranslation.Model V
attribute [local irreducible] arithmeticTranslation

theorem indexSuccessor_value (amount : Nat) (index : N) : indexSuccessor amount index.val = (index+(amount : N)).val := by
  induction amount with
  | zero => simp only [indexSuccessor,Nat.cast_zero,add_zero]
  | succ n previous =>
    simp only [indexSuccessor,previous,Nat.cast_succ,←add_assoc,val_add_one]

namespace Tower
variable {order : DefinableGlobalWellOrder V} (ladder : ClosedLadder order) (top : Ordinal V)

theorem consecutive_rigid_and_bounded {levels last : V}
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
        (graphs i) (objects i) (objects (succ i)) second partner → first = second)
    (absent : znth levels (indexSuccessor 2 last) ∉
      FourLevelFrame.paths ladder top (FourLevelFrame.prefixContext levels (objects 0))) :
    (∀ member ∈ objectExtension (pool ladder top) (books ladder top) (decoders ladder top) (objects 0) (znth levels 3),
      Supports (automorphisms (pool ladder top) (books ladder top) (znth levels 0))
        (fun graph => chainAction ladder top levels 3 graph member = member)
        (FourLevelFrame.base ladder top (FourLevelFrame.prefixContext levels (objects 0)))) ∧
    objectExtension (pool ladder top) (books ladder top) (decoders ladder top) (objects 0) (znth levels 3) ≤#
      ladder.level (succ (znth levels 0)) := by
  have zeroIn : (0 : V) ∈ succ last := (cases_mem_succ_nat natural).1
  have atThree : (3 : V) ∈ succ (indexSuccessor 3 last) :=
    indexSuccessor_mem 3 zero_mem_ω (ω_succ_closed natural) zeroIn
  have within : succ (3 : V) ⊆ succ (indexSuccessor 3 last) := chain.length ▸ chain.prefix_subset atThree
  have prefixBounded := fun i inside => bounded i (within i inside)
  have prefixProper := fun i inside => proper i (within i inside)
  have firstType : objects 0 ∈ value (types ladder top) (znth levels 2) := objectsTyped 0 zeroIn
  obtain ⟨frame,closed,finite,descent⟩ := consecutive_marked_support_descent ladder top chain natural bounded proper
    objects graphs objectsDefined graphsDefined objectsTyped graphsTyped total unique
  have initial : ∀ member ∈ objectExtension (pool ladder top) (books ladder top) (decoders ladder top) (objects 0) (znth levels 3),
      ∃ marked, MarkedFiniteSupport (pool ladder top) (books ladder top) (znth levels 0)
        (znth levels (indexSuccessor 2 last)) marked ∧
        Supports (automorphisms (pool ladder top) (books ladder top) (znth levels 0))
          (fun graph => chainAction ladder top levels 3 graph member = member) (frame ∪ marked) := descent 0 zeroIn
  exact ⟨FourLevelFrame.prefix_rigid_of_marked ladder top chain atThree prefixBounded prefixProper firstType
      closed finite initial absent,
    FourLevelFrame.prefix_cardLE_of_marked ladder top chain atThree prefixBounded prefixProper firstType
      closed finite initial absent⟩

end Tower
end OpenTuring.SetTheory.Supported
