module
public import OpenTuring.SetTheory.Supported.FiniteTypeChains
public import OpenTuring.SetTheory.Actions.ActionPullback

/-! The suffix maps of a finite type chain are group homomorphisms.
Consequently an actual action at any sort pulls back to an action of the
top automorphism group. The composition law follows the adjacent
derivatives; it does not replace a chain by a direct derivative. -/
@[expose] public section
namespace OpenTuring.SetTheory.Supported
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.Actions

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem chainTokenMaps_reverse (pool : V) {n : Nat} (levels : Fin (n + 1) → V) (graph : V) :
    ∀ i, chainTokenMaps pool levels (reverseGraph graph) i =
      reverseGraph (chainTokenMaps pool levels graph i) := by
  induction n generalizing graph with
  | zero => intro i; rfl
  | succ n ih =>
    intro i
    cases i using Fin.lastCases with
    | last => simp only [chainTokenMaps_last]
    | cast i =>
      rw [chainTokenMaps_castSucc, chainTokenMaps_castSucc, derivative_reverse]
      exact ih _ _ i

theorem chainTokenMaps_defined (pool : V) {n : Nat} (levels : Fin (n + 1) → V) :
    ∀ i, ℒₛₑₜ-function₁[V] (fun graph => chainTokenMaps pool levels graph i) := by
  induction n with
  | zero => intro i; exact Language.DefinableFunction.projection 0
  | succ n ih =>
    intro i
    cases i using Fin.lastCases with
    | last =>
      simp only [chainTokenMaps_last]
      exact Language.DefinableFunction.projection 0
    | cast i =>
      simp only [chainTokenMaps_castSucc]
      exact Language.DefinableFunction₁.comp
        (F := fun graph => chainTokenMaps pool (fun j => levels j.castSucc) graph i)
        (hF := ih (fun j => levels j.castSucc) i)
        (Language.DefinableFunction₄.comp (F := derivative) (hF := derivative_defined)
          (Language.DefinableFunction.const pool)
          (Language.DefinableFunction.const (levels (Fin.last n).castSucc))
          (Language.DefinableFunction.const (levels (Fin.last (n + 1))))
          (Language.DefinableFunction.projection 0))

theorem ProperTypeChain.identity {order : DefinableGlobalWellOrder V}
    {pool : V} {n : Nat} {levels : Fin (n + 1) → V}
    (chain : ProperTypeChain pool levels) (closed : ClosedPool order pool) :
    ∀ i, chainTokenMaps pool levels (SetTheory.identity (tokens pool (levels (Fin.last n)))) i =
      SetTheory.identity (tokens pool (levels i)) := by
  induction n with
  | zero =>
    intro i
    rw [Fin.fin_one_eq_zero i]
    rfl
  | succ n ih =>
    intro i
    cases i using Fin.lastCases with
    | last => exact chainTokenMaps_last ..
    | cast i =>
      rw [chainTokenMaps_castSucc,
        derivative_identity closed (chain.indices (Fin.last (n + 1))).1
          (chain.indices (Fin.last (n + 1))).2.1 (chain.increases (Fin.last n))]
      exact ih chain.prefix i

theorem ProperTypeChain.compose {order : DefinableGlobalWellOrder V}
    {pool books : V} {n : Nat} {levels : Fin (n + 1) → V}
    (chain : ProperTypeChain pool levels) (closed : ClosedPool order pool)
    {first second : V}
    (one : first ∈ automorphisms pool books (levels (Fin.last n)))
    (two : second ∈ automorphisms pool books (levels (Fin.last n))) :
    ∀ i, chainTokenMaps pool levels (SetTheory.compose first second) i =
      SetTheory.compose (chainTokenMaps pool levels first i) (chainTokenMaps pool levels second i) := by
  induction n generalizing first second with
  | zero => intro i; rfl
  | succ n ih =>
    intro i
    cases i using Fin.lastCases with
    | last => simp only [chainTokenMaps_last]
    | cast i =>
      rw [chainTokenMaps_castSucc, chainTokenMaps_castSucc, chainTokenMaps_castSucc,
        derivative_compose ((mem_automorphisms ..).mp one) ((mem_automorphisms ..).mp two)
          closed (chain.indices (Fin.last (n + 1))).1
          (chain.indices (Fin.last (n + 1))).2.1 (chain.increases (Fin.last n))]
      have firstIn := chain.token_maps closed one (Fin.last n).castSucc
      have secondIn := chain.token_maps closed two (Fin.last n).castSucc
      simp only [chainTokenMaps_castSucc, chainTokenMaps_last] at firstIn secondIn
      exact ih chain.prefix firstIn secondIn i

theorem ProperTypeChain.pullback_action {order : DefinableGlobalWellOrder V}
    {pool books : V} {n : Nat} {levels : Fin (n + 1) → V}
    {domain : V → Prop} {act : V → V → V}
    (chain : ProperTypeChain pool levels) (closed : ClosedPool order pool) (sort : Fin (n + 1))
    (action : GroupAction (tokens pool (levels sort)) (automorphisms pool books (levels sort)) domain act) :
    GroupAction (tokens pool (levels (Fin.last n))) (automorphisms pool books (levels (Fin.last n)))
      domain (fun graph object => act (chainTokenMaps pool levels graph sort) object) := by
  apply action.pullback (fun graph => chainTokenMaps pool levels graph sort)
  · intro graph graphIn
    exact chain.token_maps closed graphIn sort
  · exact chain.identity closed sort
  · intro first firstIn second secondIn
    exact chain.compose closed firstIn secondIn sort

end OpenTuring.SetTheory.Supported
