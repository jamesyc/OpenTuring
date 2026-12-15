module
public import OpenTuring.SetTheory.Supported.CoordinateChildren

/-! A fixed first-order definition of the least closed token set.  Its
existence and finiteness are derived from the actual coordinate system. -/
@[expose] public section

namespace OpenTuring.SetTheory.Supported

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order

def closedTokensDef : SetTheorySemisentence 4 :=
  f“pool books level Q. (∀ token ∈ Q, !tokenAtDef pool level token) ∧
    ∀ token ∈ Q, ∀ child ∈ !coordinateChildrenDef pool books level token, child ∈ Q”

def tokenClosureDef : SetTheorySemisentence 5 :=
  “pool books level seed Q. !closedTokensDef pool books level Q ∧ (∀ x ∈ seed, x ∈ Q) ∧
    ∀ R, !closedTokensDef pool books level R → (∀ x ∈ seed, x ∈ R) → ∀ x ∈ Q, x ∈ R”

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

def ClosedTokens (pool books level Q : V) : Prop :=
  (∀ token ∈ Q, TokenAt pool level token) ∧
    ∀ token ∈ Q, ∀ child ∈ coordinateChildren pool books level token, child ∈ Q

def TokenClosure (pool books level seed Q : V) : Prop :=
  ClosedTokens pool books level Q ∧ seed ⊆ Q ∧
    ∀ R, ClosedTokens pool books level R → seed ⊆ R → Q ⊆ R

theorem closedTokens_defines :
    Defined (fun v : Fin 4 → V => ClosedTokens (v 0) (v 1) (v 2) (v 3)) closedTokensDef :=
  .mk fun v => by
    simp [closedTokensDef, tokenAtDef_defines.iff, coordinateChildren_defines.iff, ClosedTokens]

theorem tokenClosure_defines :
    Defined (fun v : Fin 5 → V => TokenClosure (v 0) (v 1) (v 2) (v 3) (v 4)) tokenClosureDef :=
  .mk fun v => by simp [tokenClosureDef, closedTokens_defines.iff, TokenClosure, subset_def]

theorem closedTokens_iff {order : DefinableGlobalWellOrder V} {pool level : V}
    (closed : ClosedPool order pool) (index : level ∈ pool) (books Q : V) :
    ClosedTokens pool books level Q ↔ (tokenParentSystem closed index books).Closed Q := by
  constructor
  · exact fun h => ⟨fun token member => (mem_tokens pool level token).mpr (h.1 token member), h.2⟩
  · exact fun h => ⟨fun token member => (mem_tokens pool level token).mp (h.1 token member), h.2⟩

theorem TokenClosure.unique {pool books level seed first second : V}
    (one : TokenClosure pool books level seed first) (two : TokenClosure pool books level seed second) :
    first = second := SetTheory.subset_antisymm (one.2.2 second two.1 two.2.1) (two.2.2 first one.1 one.2.1)

theorem tokenClosure_exists {order : DefinableGlobalWellOrder V} {pool level seed : V}
    (closed : ClosedPool order pool) (index : level ∈ pool) (books : V)
    (finite : InternallyFinite seed) (typed : seed ⊆ tokens pool level) :
    ∃ Q, InternallyFinite Q ∧ TokenClosure pool books level seed Q ∧ Q ∈ pool := by
  let system := tokenParentSystem closed index books
  let Q := system.closure seed
  have spec := finite_token_closure closed index books finite typed
  have qClosed : ClosedTokens pool books level Q :=
    (closedTokens_iff closed index books Q).mpr spec.1.2.1
  refine ⟨Q, spec.1.1, ⟨qClosed, spec.1.2.2, ?_⟩, ?_⟩
  · exact fun R rClosed contains => spec.2 R ((closedTokens_iff closed index books R).mp rClosed) contains
  · exact closed.finite spec.1.1 (fun token member => (qClosed.1 token member).in_closedPool closed)

theorem tokenClosure_preserves {order : DefinableGlobalWellOrder V} {pool level seed Q : V}
    (closed : ClosedPool order pool) (index : level ∈ pool) (books : V)
    (finite : InternallyFinite seed) (typed : seed ⊆ tokens pool level)
    (closure : TokenClosure pool books level seed Q)
    (P : V → Prop) (defined : ℒₛₑₜ-predicate[V] P) (initial : ∀ token ∈ seed, P token)
    (preserved : ∀ token, TokenAt pool level token → P token →
      ∀ child ∈ coordinateChildren pool books level token, P child) : ∀ token ∈ Q, P token := by
  let system := tokenParentSystem closed index books
  have spec := finite_token_closure closed index books finite typed
  have selected : TokenClosure pool books level seed (system.closure seed) :=
    ⟨(closedTokens_iff closed index books _).mpr spec.1.2.1, spec.1.2.2,
      fun R rClosed contains => spec.2 R ((closedTokens_iff closed index books R).mp rClosed) contains⟩
  rw [closure.unique selected]
  exact system.closure_preserves finite typed P defined initial
    (fun token member => preserved token ((mem_tokens pool level token).mp member))

end OpenTuring.SetTheory.Supported
