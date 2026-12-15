module
public import OpenTuring.SetTheory.Supported.DerivativeChains
public import OpenTuring.SetTheory.Actions.ActionPullback

/-! Identity and composition for arbitrary internally finite derivative
chains, and the induced action on the final level. The proofs induct over
the host natural-number domain, not over an external chain length. -/
@[expose] public section
namespace OpenTuring.SetTheory.Supported
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.Actions

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem LevelChain.derivative_identity {order : DefinableGlobalWellOrder V}
    {pool levels count : V} (chain : LevelChain pool levels count) (closed : ClosedPool order pool) :
    ∀ i ∈ succ count, derivativeChain pool levels (SetTheory.identity (tokens pool (znth levels 0))) i =
      SetTheory.identity (tokens pool (znth levels i)) := by
  let _ := derivativeChain_parameter_defined pool levels (SetTheory.identity (tokens pool (znth levels 0)))
  let _ := tokens_defined (V := V)
  have all : ∀ i ∈ (ω : V), i ∈ succ count →
      derivativeChain pool levels (SetTheory.identity (tokens pool (znth levels 0))) i =
        SetTheory.identity (tokens pool (znth levels i)) := by
    apply naturalNumber_induction
    · definability
    · exact fun _ => derivativeChain_zero ..
    · intro i natural previous next
      have inside := chain.index_previous next
      have oldIn := mem_succ_iff.mpr (Or.inr inside)
      rw [derivativeChain_succ pool levels _ natural, previous oldIn]
      exact Supported.derivative_identity closed (chain.indices i oldIn).2
        (chain.indices i oldIn).1 (chain.descends i inside)
  exact fun i inside => all i (IsTransitive.ω.transitive _ (ω_succ_closed chain.natural) _ inside) inside

theorem LevelChain.derivative_compose {order : DefinableGlobalWellOrder V}
    {pool books levels count first second : V} (chain : LevelChain pool levels count)
    (closed : ClosedPool order pool)
    (one : Automorphism pool books (znth levels 0) first)
    (two : Automorphism pool books (znth levels 0) second) :
    ∀ i ∈ succ count,
      derivativeChain pool levels (SetTheory.compose first second) i =
        SetTheory.compose (derivativeChain pool levels first i) (derivativeChain pool levels second i) := by
  let _ := derivativeChain_parameter_defined pool levels (SetTheory.compose first second)
  let _ := derivativeChain_parameter_defined pool levels first
  let _ := derivativeChain_parameter_defined pool levels second
  let _ := Graphs.compose_defines (V := V) |>.to_definable
  have all : ∀ i ∈ (ω : V), i ∈ succ count →
      derivativeChain pool levels (SetTheory.compose first second) i =
        SetTheory.compose (derivativeChain pool levels first i) (derivativeChain pool levels second i) := by
    apply naturalNumber_induction
    · definability
    · intro _
      simp only [derivativeChain_zero]
    · intro i natural previous next
      have inside := chain.index_previous next
      have oldIn := mem_succ_iff.mpr (Or.inr inside)
      rw [derivativeChain_succ pool levels _ natural, previous oldIn,
        derivativeChain_succ pool levels first natural, derivativeChain_succ pool levels second natural]
      exact Supported.derivative_compose (chain.derivative_automorphism closed one i oldIn)
        (chain.derivative_automorphism closed two i oldIn) closed (chain.indices i oldIn).2
        (chain.indices i oldIn).1 (chain.descends i inside)
  exact fun i inside => all i (IsTransitive.ω.transitive _ (ω_succ_closed chain.natural) _ inside) inside

theorem LevelChain.pullback_action {order : DefinableGlobalWellOrder V}
    {pool books levels count : V} {domain : V → Prop} {act : V → V → V}
    (chain : LevelChain pool levels count) (closed : ClosedPool order pool)
    (action : GroupAction (tokens pool (znth levels count)) (automorphisms pool books (znth levels count)) domain act) :
    GroupAction (tokens pool (znth levels 0)) (automorphisms pool books (znth levels 0)) domain
      (fun graph object => act (derivativeChain pool levels graph count) object) := by
  apply action.pullback (fun graph => derivativeChain pool levels graph count)
  · intro graph graphIn
    exact (mem_automorphisms ..).mpr
      (chain.derivative_automorphism closed ((mem_automorphisms ..).mp graphIn) count (mem_succ_self count))
  · exact chain.derivative_identity closed count (mem_succ_self count)
  · intro first firstIn second secondIn
    exact chain.derivative_compose closed ((mem_automorphisms ..).mp firstIn) ((mem_automorphisms ..).mp secondIn)
      count (mem_succ_self count)

end OpenTuring.SetTheory.Supported
