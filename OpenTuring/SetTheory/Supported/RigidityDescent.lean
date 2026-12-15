module
public import OpenTuring.SetTheory.Supported.RelationSupports
public import OpenTuring.SetTheory.Supported.Markers
public import OpenTuring.SetTheory.Supported.Automorphisms
public import OpenTuring.SetTheory.Order.FiniteBackwardInduction

/-! Backwards propagation of marked finite supports through an internally
finite family of supported injections. Each step chooses only one partner
for the current member. Definable finite induction proves the universal
claim without choosing an externally infinite sequence of partners. -/
@[expose] public section
namespace OpenTuring.SetTheory.Supported
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Actions

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

def MarkedFiniteSupport (pool books height marker : V) (points : V) : Prop :=
  ClosedTokens pool books height points ∧ InternallyFinite points ∧
    ∀ token ∈ points, Marked marker token

theorem markedFiniteSupport_defined (pool books height marker : V) :
    ℒₛₑₜ-predicate[V] (MarkedFiniteSupport pool books height marker) := by
  let _ := closedTokens_defines (V := V) |>.to_definable
  let _ := internallyFinite_defined (V := V)
  let _ := marked_defined (V := V)
  unfold MarkedFiniteSupport
  definability

def HasMarkedSupport (pool books height marker frame : V) (act : V → V → V → V)
    (index object : V) : Prop :=
  ∃ points, MarkedFiniteSupport pool books height marker points ∧
    Supports (automorphisms pool books height)
      (fun graph => act index graph object = object) (frame ∪ points)

theorem hasMarkedSupport_defined (pool books height marker frame : V)
    (act : V → V → V → V) (defined : ℒₛₑₜ-function₃[V] act) :
    ℒₛₑₜ-relation[V] (HasMarkedSupport pool books height marker frame act) := by
  let _ := defined
  let _ := markedFiniteSupport_defined (V := V) pool books height marker
  let _ := fixes_defined (V := V)
  unfold HasMarkedSupport Supports
  definability

theorem marked_support_descent {pool books height marker frame last : V}
    (natural : last ∈ (ω : V)) (members : V → V)
    (membersDefined : ℒₛₑₜ-function₁[V] members)
    (act : V → V → V → V) (actDefined : ℒₛₑₜ-function₃[V] act)
    (relation : V → V → V → Prop)
    (total : ∀ i ∈ last, ∀ object ∈ members i,
      ∃ partner ∈ members (succ i), relation i object partner)
    (unique : ∀ i ∈ last, ∀ first second partner,
      relation i first partner → relation i second partner → first = second)
    (preserved : ∀ i ∈ last, ∀ graph ∈ automorphisms pool books height,
      Fixes graph frame → ∀ object partner, relation i object partner →
        relation i (act i graph object) (act (succ i) graph partner))
    (terminal : ∀ object ∈ members last,
      HasMarkedSupport pool books height marker frame act last object) :
    ∀ i ∈ succ last, ∀ object ∈ members i,
      HasMarkedSupport pool books height marker frame act i object := by
  have predicate : ℒₛₑₜ-predicate[V] (fun i => ∀ object ∈ members i,
      HasMarkedSupport pool books height marker frame act i object) := by
    let _ := membersDefined
    let _ := hasMarkedSupport_defined pool books height marker frame act actDefined
    definability
  apply finite_backward_induction predicate natural terminal
  intro i inside next object member
  obtain ⟨partner, partnerIn, edge⟩ := total i inside object member
  obtain ⟨points, marked, supported⟩ := next partner partnerIn
  refine ⟨points, marked, ?_⟩
  exact supports_unique_preimage supported edge (unique i inside)
    (fun graph graphIn fixed => preserved i inside graph graphIn
      (fixed.mono (fun _ member => mem_union_iff.mpr (.inl member))))

end OpenTuring.SetTheory.Supported
