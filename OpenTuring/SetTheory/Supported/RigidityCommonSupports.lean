module
public import OpenTuring.SetTheory.Supported.RigidityGraphDescent
public import OpenTuring.SetTheory.Supported.TowerChainPrefixSupports

/-! The common support used in finite rigidity descent is constructed
from the actual internally finite graph/set families. No common-frame
existence premise is added to the descent theorem. -/
@[expose] public section
namespace OpenTuring.SetTheory.Supported
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.Actions

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

namespace Tower
variable {order : DefinableGlobalWellOrder V} (ladder : ClosedLadder order) (top : Ordinal V)

theorem singleton_graph_descent_with_common_frame {levels penultimate last : V}
    (chain : LevelChain (pool ladder top) levels (succ penultimate))
    (natural : last ∈ (ω : V))
    (bounded : ∀ j ∈ succ (succ penultimate), znth levels j ∈ succ (top : V))
    (proper : ∀ j ∈ succ (succ penultimate), znth levels j ≠ 0)
    (positions objects graphs : V → V)
    (positionsDefined : ℒₛₑₜ-function₁[V] positions) (objectsDefined : ℒₛₑₜ-function₁[V] objects)
    (graphsDefined : ℒₛₑₜ-function₁[V] graphs)
    (terminalPosition : positions last = succ penultimate)
    (terminalSet : objects last ∈ value (types ladder top) (znth levels penultimate))
    (windows : V → Fin 5 → V)
    (windowsDefined : ∀ slot, ℒₛₑₜ-function₁[V] (fun index => windows index slot))
    (available : ∀ i ∈ last, ∀ j, windows i j ∈ succ (succ penultimate))
    (adjacent : ∀ i ∈ last, ∀ j : Fin 4, windows i j.castSucc = succ (windows i j.succ))
    (sourcePosition : ∀ i ∈ last, windows i 1 = positions i)
    (targetPosition : ∀ i ∈ last, windows i 0 = positions (succ i))
    (graphType : ∀ i ∈ last, graphs i ∈ value (types ladder top) (znth levels (windows i 4)))
    (sourceType : ∀ i ∈ last, objects i ∈ value (types ladder top) (znth levels (windows i 2)))
    (targetType : ∀ i ∈ last, objects (succ i) ∈ value (types ladder top) (znth levels (windows i 1)))
    (total : ∀ i ∈ last, ∀ source ∈ chainMembers ladder top levels positions objects i,
      ∃ target ∈ chainMembers ladder top levels positions objects (succ i),
        SingletonGraphEdge ladder top (fun j => znth levels (windows i j)) (graphs i) source target)
    (unique : ∀ i ∈ last, ∀ first second partner,
      RestrictedSingletonGraphEdge ladder top (fun j => znth levels (windows i j))
        (graphs i) (objects i) (objects (succ i)) first partner →
      RestrictedSingletonGraphEdge ladder top (fun j => znth levels (windows i j))
        (graphs i) (objects i) (objects (succ i)) second partner → first = second) :
    ∃ frame, ClosedTokens (pool ladder top) (books ladder top) (znth levels 0) frame ∧
      InternallyFinite frame ∧
      ∀ i ∈ succ last, ∀ object ∈ chainMembers ladder top levels positions objects i,
        HasMarkedSupport (pool ladder top) (books ladder top) (znth levels 0) (znth levels penultimate) frame
          (fun index graph object => chainAction ladder top levels (positions index) graph object) i object := by
  have finite : InternallyFinite last := .natural natural
  obtain ⟨graphFrame,_,graphClosed,graphFinite,graphSupported⟩ := chain_family_closed_support_exists ladder top chain
    finite (fun i => windows i 4) graphs (windowsDefined 4) graphsDefined
    (fun i inside => available i inside 4) (fun i inside => bounded _ (available i inside 4))
    (fun i inside => proper _ (available i inside 4)) graphType
  obtain ⟨sourceFrame,_,sourceClosed,sourceFinite,sourceSupported⟩ := chain_family_closed_support_exists ladder top chain
    finite (fun i => windows i 2) objects (windowsDefined 2) objectsDefined
    (fun i inside => available i inside 2) (fun i inside => bounded _ (available i inside 2))
    (fun i inside => proper _ (available i inside 2)) sourceType
  have targetDefined : ℒₛₑₜ-function₁[V] (fun i => objects (succ i)) :=
    Language.DefinableFunction₁.comp (hF := objectsDefined) (by definability)
  obtain ⟨targetFrame,_,targetClosed,targetFinite,targetSupported⟩ := chain_family_closed_support_exists ladder top chain
    finite (fun i => windows i 1) (fun i => objects (succ i)) (windowsDefined 1) targetDefined
    (fun i inside => available i inside 1) (fun i inside => bounded _ (available i inside 1))
    (fun i inside => proper _ (available i inside 1)) targetType
  let frame := (graphFrame ∪ sourceFrame) ∪ targetFrame
  have graphSub : graphFrame ⊆ frame := fun _ member => mem_union_iff.mpr (.inl (mem_union_iff.mpr (.inl member)))
  have sourceSub : sourceFrame ⊆ frame := fun _ member => mem_union_iff.mpr (.inl (mem_union_iff.mpr (.inr member)))
  have targetSub : targetFrame ⊆ frame := fun _ member => mem_union_iff.mpr (.inr member)
  refine ⟨frame,(graphClosed.union sourceClosed).union targetClosed,
    (graphFinite.union sourceFinite).union targetFinite,?_⟩
  exact singleton_graph_marked_support_descent ladder top chain natural bounded proper positions objects graphs
    positionsDefined objectsDefined terminalPosition terminalSet windows available adjacent sourcePosition targetPosition
    graphType sourceType targetType
    (fun i inside => (graphSupported i inside).mono graphSub)
    (fun i inside => (sourceSupported i inside).mono sourceSub)
    (fun i inside => (targetSupported i inside).mono targetSub) total unique

end Tower
end OpenTuring.SetTheory.Supported
