module
import OTAxiomCheck
import OpenTuring.SetTheory.Supported.PoolGenericity
import OpenTuring.SetTheory.Supported.PathSyntax
import OpenTuring.SetTheory.Supported.Tokens
import OpenTuring.SetTheory.Supported.Markers
import OpenTuring.SetTheory.Supported.PoolRestriction
import OpenTuring.SetTheory.Supported.LeastSupports
import OpenTuring.SetTheory.Hulls.FiniteParentClosure

set_option warningAsError true in
assert_not_imported OpenTuring.Theory.NF.Axioms OpenTuring.Theory.NFU.Semantics
  OpenTuring.Theory.I0.UltrapowerSemantics OpenTuring.Machine.PartialRun

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Supported
open OpenTuring.SetTheory.Hulls OpenTuring.SetTheory.Actions

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

example (order : DefinableGlobalWellOrder V) {pool b c : V}
    (closed : ClosedPool order pool) (one : b ∈ Pool.labels pool) (two : c ∈ Pool.labels pool)
    (different : b ≠ c) : ∃ a ∈ Pool.atoms pool, Pool.Incidence a b ∧ ¬Pool.Incidence a c :=
  Pool.different_neighbourhoods closed one two different

example (order : DefinableGlobalWellOrder V) (system : FiniteParentSystem order)
    {seed : V} (finite : InternallyFinite seed) (inside : seed ⊆ system.carrier) :
    system.Container seed (system.closure seed) ∧
      ∀ Q, system.Closed Q → seed ⊆ Q → system.closure seed ⊆ Q :=
  system.closure_spec finite inside

example {order : DefinableGlobalWellOrder V} {pool level seed : V}
    (closed : ClosedPool order pool) (index : level ∈ pool) (books : V)
    (finite : InternallyFinite seed) (typed : seed ⊆ tokens pool level) :
    ∃ Q, InternallyFinite Q ∧ TokenClosure pool books level seed Q ∧ Q ∈ pool :=
  tokenClosure_exists closed index books finite typed

example {order : DefinableGlobalWellOrder V} {pool level seed Q marker : V}
    (closed : ClosedPool order pool) (index : level ∈ pool) (books : V)
    (finite : InternallyFinite seed) (typed : seed ⊆ tokens pool level)
    (closure : TokenClosure pool books level seed Q) (initial : ∀ t ∈ seed, Marked marker t) :
    ∀ t ∈ Q, Marked marker t :=
  tokenClosure_marked closed index books finite typed closure initial

example {order : DefinableGlobalWellOrder V} {pool books level seed : V}
    (closed : ClosedPool order pool) (index : level ∈ pool) (initialIn : seed ∈ pool)
    (initial : PartialIso pool books level seed) :
    ∃ graph ∈ automorphisms pool books level, seed ⊆ graph ∧ graph ⊆ pool :=
  automorphism_extension_exists closed index initialIn initial

example {order : DefinableGlobalWellOrder V} {pool books level A B : V}
    {H : V → Prop} (closed : ClosedPool order pool) (index : level ∈ pool)
    (subgroup : SubgroupPredicate (automorphisms pool books level) H)
    (aClosed : ClosedTokens pool books level A) (bClosed : ClosedTokens pool books level B)
    (aFinite : InternallyFinite A) (bFinite : InternallyFinite B)
    (aSupport : Supports (automorphisms pool books level) H A)
    (bSupport : Supports (automorphisms pool books level) H B) :
    Supports (automorphisms pool books level) H (A ∩ B) :=
  supports_inter closed index subgroup aClosed bClosed aFinite bFinite aSupport bSupport

example {order : DefinableGlobalWellOrder V} {pool books level seed : V}
    {H : V → Prop} (closed : ClosedPool order pool) (index : level ∈ pool)
    (defined : ℒₛₑₜ-predicate[V] H) (subgroup : SubgroupPredicate (automorphisms pool books level) H)
    (finite : InternallyFinite seed) (typed : seed ⊆ tokens pool level)
    (support : Supports (automorphisms pool books level) H seed) :
    ∃ least, ClosedFiniteSupport pool books level H least ∧
      ∀ other, ClosedFiniteSupport pool books level H other → least ⊆ other :=
  least_support_exists closed index defined subgroup finite typed support

run_cmd OTAxiomCheck.check .exact OTAxiomCheck.standard [
  `OpenTuring.SetTheory.Supported.Pool.generic_atom,
  `OpenTuring.SetTheory.Supported.Pool.generic_label,
  `OpenTuring.SetTheory.Supported.Pool.labels_extensional,
  `OpenTuring.SetTheory.Supported.Pool.incidence_defines,
  `OpenTuring.SetTheory.Supported.PathAt.raise_injective,
  `OpenTuring.SetTheory.Supported.pathAtDef_defines,
  `OpenTuring.SetTheory.Supported.raiseToken_incidence,
  `OpenTuring.SetTheory.Supported.coloured_defines,
  `OpenTuring.SetTheory.Supported.coordinateChildren_defines,
  `OpenTuring.SetTheory.Supported.coordinateChildren_spec,
  `OpenTuring.SetTheory.Supported.tokenClosure_defines,
  `OpenTuring.SetTheory.Supported.tokenClosure_exists,
  `OpenTuring.SetTheory.Supported.tokenClosure_marked,
  `OpenTuring.SetTheory.Supported.tokenClosure_restrict,
  `OpenTuring.SetTheory.Supported.coordinateTuple_recovered,
  `OpenTuring.SetTheory.Supported.partialIso_defines,
  `OpenTuring.SetTheory.Supported.coloured_extension_exists,
  `OpenTuring.SetTheory.Supported.partialIso_extension,
  `OpenTuring.SetTheory.Supported.partialIso_directed_union,
  `OpenTuring.SetTheory.Supported.automorphisms_defines,
  `OpenTuring.SetTheory.Supported.automorphism_extension_exists,
  `OpenTuring.SetTheory.Supported.fresh_copy_exists,
  `OpenTuring.SetTheory.Supported.automorphism_family,
  `OpenTuring.SetTheory.Supported.supports_inter,
  `OpenTuring.SetTheory.Supported.fixed_tokens_iff,
  `OpenTuring.SetTheory.Supported.least_support_exists,
  `OpenTuring.SetTheory.Hulls.intersectionCore_spec,
  `OpenTuring.SetTheory.Hulls.FiniteParentSystem.extension,
  `OpenTuring.SetTheory.Order.ClosedPool.ordinal_history_range,
  `OpenTuring.SetTheory.Hulls.finite_extension,
  `OpenTuring.SetTheory.Order.internallyFinite_iff_finiteSet,
  `OpenTuring.SetTheory.Hulls.FiniteParentSystem.closure_spec,
  `OpenTuring.SetTheory.Hulls.FiniteParentSystem.closure_preserves]
