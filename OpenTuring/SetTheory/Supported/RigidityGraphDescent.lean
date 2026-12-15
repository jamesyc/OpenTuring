module
public import OpenTuring.SetTheory.Supported.RestrictedRelationGraphSupports
public import OpenTuring.SetTheory.Supported.RigidityTerminalSupports

/-! Internal backwards descent through actual singleton-valued graphs.
The common frame fixes the selected graph and its named source and target
sets. The terminal marked supports are constructed by the tower; they are
not an extra premise. No equivariance of a witness-selection order is used. -/
@[expose] public section
namespace OpenTuring.SetTheory.Supported.Tower
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.Actions

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {order : DefinableGlobalWellOrder V} (ladder : ClosedLadder order) (top : Ordinal V)

noncomputable def chainMembers (levels : V) (positions objects : V → V) (index : V) : V :=
  objectExtension (pool ladder top) (books ladder top) (decoders ladder top)
    (objects index) (znth levels (positions index))

theorem chainMembers_defined (levels : V) (positions objects : V → V)
    (positionsDefined : ℒₛₑₜ-function₁[V] positions) (objectsDefined : ℒₛₑₜ-function₁[V] objects) :
    ℒₛₑₜ-function₁[V] (chainMembers ladder top levels positions objects) :=
  Language.DefinableFunction₅.comp (hF := objectExtension_defines.to_definable)
    (Language.DefinableFunction.const (pool ladder top))
    (Language.DefinableFunction.const (books ladder top))
    (Language.DefinableFunction.const (decoders ladder top)) objectsDefined
    (Language.DefinableFunction₂.comp (F := znth) (Language.DefinableFunction.const levels) positionsDefined)

theorem chainPositionAction_defined (levels : V) (positions : V → V)
    (positionsDefined : ℒₛₑₜ-function₁[V] positions) :
    ℒₛₑₜ-function₃[V] (fun index graph object => chainAction ladder top levels (positions index) graph object) :=
  Language.DefinableFunction₄.comp (hF := chainAction_uniform_defined ladder top)
    (Language.DefinableFunction.const levels)
    (Language.DefinableFunction₁.comp (hF := positionsDefined) (Language.DefinableFunction.projection 0))
    (Language.DefinableFunction.projection 1) (Language.DefinableFunction.projection 2)

theorem singleton_graph_marked_support_descent {levels penultimate last frame : V}
    (chain : LevelChain (pool ladder top) levels (succ penultimate))
    (natural : last ∈ (ω : V))
    (bounded : ∀ j ∈ succ (succ penultimate), znth levels j ∈ succ (top : V))
    (proper : ∀ j ∈ succ (succ penultimate), znth levels j ≠ 0)
    (positions objects graphs : V → V)
    (positionsDefined : ℒₛₑₜ-function₁[V] positions) (objectsDefined : ℒₛₑₜ-function₁[V] objects)
    (terminalPosition : positions last = succ penultimate)
    (terminalSet : objects last ∈ value (types ladder top) (znth levels penultimate))
    (windows : V → Fin 5 → V)
    (available : ∀ i ∈ last, ∀ j, windows i j ∈ succ (succ penultimate))
    (adjacent : ∀ i ∈ last, ∀ j : Fin 4, windows i j.castSucc = succ (windows i j.succ))
    (sourcePosition : ∀ i ∈ last, windows i 1 = positions i)
    (targetPosition : ∀ i ∈ last, windows i 0 = positions (succ i))
    (graphType : ∀ i ∈ last, graphs i ∈ value (types ladder top) (znth levels (windows i 4)))
    (sourceType : ∀ i ∈ last, objects i ∈ value (types ladder top) (znth levels (windows i 2)))
    (targetType : ∀ i ∈ last, objects (succ i) ∈ value (types ladder top) (znth levels (windows i 1)))
    (graphSupport : ∀ i ∈ last,
      Supports (automorphisms (pool ladder top) (books ladder top) (znth levels 0))
        (fun graph => chainAction ladder top levels (windows i 4) graph (graphs i) = graphs i) frame)
    (sourceSupport : ∀ i ∈ last,
      Supports (automorphisms (pool ladder top) (books ladder top) (znth levels 0))
        (fun graph => chainAction ladder top levels (windows i 2) graph (objects i) = objects i) frame)
    (targetSupport : ∀ i ∈ last,
      Supports (automorphisms (pool ladder top) (books ladder top) (znth levels 0))
        (fun graph => chainAction ladder top levels (windows i 1) graph (objects (succ i)) = objects (succ i)) frame)
    (total : ∀ i ∈ last, ∀ source ∈ chainMembers ladder top levels positions objects i,
      ∃ target ∈ chainMembers ladder top levels positions objects (succ i),
        SingletonGraphEdge ladder top (fun j => znth levels (windows i j)) (graphs i) source target)
    (unique : ∀ i ∈ last, ∀ first second partner,
      RestrictedSingletonGraphEdge ladder top (fun j => znth levels (windows i j))
        (graphs i) (objects i) (objects (succ i)) first partner →
      RestrictedSingletonGraphEdge ladder top (fun j => znth levels (windows i j))
        (graphs i) (objects i) (objects (succ i)) second partner → first = second) :
    ∀ i ∈ succ last, ∀ object ∈ chainMembers ladder top levels positions objects i,
      HasMarkedSupport (pool ladder top) (books ladder top) (znth levels 0) (znth levels penultimate) frame
        (fun index graph object => chainAction ladder top levels (positions index) graph object) i object := by
  let relation (i source target : V) : Prop :=
    RestrictedSingletonGraphEdge ladder top (fun j => znth levels (windows i j))
      (graphs i) (objects i) (objects (succ i)) source target
  apply marked_support_descent natural (chainMembers ladder top levels positions objects)
    (chainMembers_defined ladder top levels positions objects positionsDefined objectsDefined)
    (fun index graph object => chainAction ladder top levels (positions index) graph object)
    (chainPositionAction_defined ladder top levels positions positionsDefined) relation
  · intro i inside source member
    obtain ⟨target, targetIn, edge⟩ := total i inside source member
    refine ⟨target, targetIn, ?_⟩
    exact ⟨by simpa only [chainMembers, sourcePosition i inside] using member,
      by simpa only [chainMembers, targetPosition i inside] using targetIn, edge⟩
  · exact unique
  · intro i inside moving movingIn fixed source target related
    simpa only [sourcePosition i inside, targetPosition i inside] using
      restricted_singleton_graph_edge_preserved ladder top chain (windows i) (available i inside)
        (fun j => bounded _ (available i inside j)) (fun j => proper _ (available i inside j))
        (adjacent i inside) (graphType i inside) (sourceType i inside) (targetType i inside)
        (graphSupport i inside) (sourceSupport i inside) (targetSupport i inside)
        moving movingIn fixed source target related
  · intro object member
    have finalInside := mem_succ_self (succ penultimate)
    have priorInside : penultimate ∈ succ (succ penultimate) := mem_succ_iff.mpr (.inr (mem_succ_self _))
    have memberType : object ∈ value (types ladder top) (znth levels (succ penultimate)) :=
      extension_typed ladder top (bounded _ priorInside) (proper _ priorInside) (proper _ finalInside)
        (chain.descends _ (mem_succ_self _)) terminalSet object
        (by simpa only [chainMembers, terminalPosition] using member)
    obtain ⟨support, _, marked, supported⟩ := chain_terminal_marked_support ladder top chain
      (bounded _ finalInside) (proper _ finalInside) memberType
    refine ⟨support, marked, ?_⟩
    intro graph graphIn fixed
    change chainAction ladder top levels (positions last) graph object = object
    rw [terminalPosition]
    exact supported graph graphIn (fixed.mono (fun _ inside => mem_union_iff.mpr (.inr inside)))

end OpenTuring.SetTheory.Supported.Tower
