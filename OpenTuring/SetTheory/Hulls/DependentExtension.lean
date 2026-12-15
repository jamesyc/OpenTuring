module
public import OpenTuring.SetTheory.Hulls.FiniteParentClosure
public import OpenTuring.SetTheory.Hulls.FiniteExtension

/-! Extension through internally finite dependencies, by first-order
induction on their decreasing vertex labels.  Definable state invariants
can be preserved by supplying an actual ready-point construction. -/
@[expose] public section

namespace OpenTuring.SetTheory.Hulls.FiniteParentSystem

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

noncomputable def restrict {order : DefinableGlobalWellOrder V} (system : FiniteParentSystem order)
    {Q : V} (closed : system.Closed Q) : FiniteParentSystem order where
  carrier := Q
  vertex := system.vertex
  vertex_defined := system.vertex_defined
  children := system.children
  children_defined := system.children_defined
  children_inside := closed.2
  children_finite := fun point member => system.children_finite point (closed.1 point member)
  children_earlier := fun point member => system.children_earlier point (closed.1 point member)

theorem extension {order : DefinableGlobalWellOrder V} (system : FiniteParentSystem order)
    (State : V → Prop) (stateDefined : ℒₛₑₜ-predicate[V] State)
    (Extends : V → V → Prop) (extendsDefined : ℒₛₑₜ-relation[V] Extends)
    (reflexive : ∀ state, Extends state state)
    (transitive : ∀ {first middle last}, Extends first middle → Extends middle last → Extends first last)
    (Covers : V → V → Prop) (coversDefined : ℒₛₑₜ-relation[V] Covers)
    (monotone : ∀ {first second point}, Extends first second → Covers first point → Covers second point)
    (ready : ∀ point ∈ system.carrier, ∀ state, State state →
      (∀ child ∈ system.children point, Covers state child) →
      ∃ next, State next ∧ Extends state next ∧ Covers next point) :
    ∀ point ∈ system.carrier, ∀ state, State state → ∃ next, State next ∧ Extends state next ∧ Covers next point := by
  let P (vertex : V) := ∀ point ∈ system.carrier, system.vertex point = vertex →
    ∀ state, State state → ∃ next, State next ∧ Extends state next ∧ Covers next point
  have defined : ℒₛₑₜ-predicate[V] P := by
    let _ := stateDefined
    let _ := extendsDefined
    let _ := coversDefined
    let _ := system.vertex_defined
    unfold P
    definability
  have all : ∀ vertex, P vertex := by
    apply order.induction defined
    intro vertex previous point pointIn reads state good
    obtain ⟨middle, middleGood, firstExtension, childrenCovered⟩ := finite_extension
      (system.children_finite point pointIn) State stateDefined Extends extendsDefined reflexive transitive
      Covers coversDefined monotone
      (fun child member next nextGood => previous (system.vertex child)
        (reads ▸ system.children_earlier point pointIn child member)
        child (system.children_inside point pointIn child member) rfl next nextGood) state good
    obtain ⟨last, lastGood, secondExtension, covered⟩ := ready point pointIn middle middleGood childrenCovered
    exact ⟨last, lastGood, transitive firstExtension secondExtension, covered⟩
  exact fun point pointIn state good => all (system.vertex point) point pointIn rfl state good

end OpenTuring.SetTheory.Hulls.FiniteParentSystem
