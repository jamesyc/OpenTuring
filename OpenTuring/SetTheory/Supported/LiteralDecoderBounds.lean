module
public import OpenTuring.SetTheory.Supported.DecodingEquivariance
public import OpenTuring.SetTheory.Supported.ClosureBounds
public import OpenTuring.SetTheory.Supported.FixedTokens

/-! A descriptor of a literal litter must carry its label token in its
coordinate closure. Consequently the decoded label is bounded by an
actual vertex of the descriptor tuple. -/
@[expose] public section

namespace OpenTuring.SetTheory.Supported

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.Actions

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem decoded_literal_in_closure {order : DefinableGlobalWellOrder V}
    {pool books level decoder actions carrier code tuple label Q : V}
    (closed : ClosedPool order pool) (index : level ∈ pool) (ordinal : IsOrdinal level) (proper : level ≠ 0)
    (decoding : Decoding pool books level carrier decoder)
    (equivariance : ∀ graph ∈ automorphisms pool books level,
      DecodingCommutes pool books level decoder graph (value actions graph))
    (raw : ∀ graph ∈ automorphisms pool books level,
      value (value actions graph) 0 = atomDerivative pool level graph)
    (descriptor : Descriptor pool books level code tuple) (labelIn : label ∈ Pool.labels pool)
    (entry : (⟨(⟨code, tuple⟩ₖ : V), literal pool label⟩ₖ : V) ∈ decoder)
    (closure : TokenClosure pool books level (range tuple) Q) :
    (⟨label, ({level} : V)⟩ₖ : V) ∈ Q := by
  have labelData := (Pool.mem_labels pool label).mp labelIn
  have tokenType : TokenAt pool level (⟨label, ({level} : V)⟩ₖ : V) :=
    TokenAt.code closed index labelData.1 (PathAt.singleton ordinal proper) (Or.inr labelData.2)
      (fun zero => (proper zero).elim)
  apply (fixed_tokens_iff closed index descriptor.tuple.range_finite descriptor.tuple.entries closure tokenType).mp
  intro graph graphIn fixed
  have auto := (mem_automorphisms pool books level graph).mp graphIn
  obtain ⟨target, _, labelEdge⟩ := exists_of_mem_function
    (auto.labelDerivative closed index ordinal proper).function label labelIn
  have moveFixed := (equivariance graph graphIn).fixed decoding descriptor entry fixed
  have moveLiteral := movePreobject_literal closed index ordinal proper auto (raw graph graphIn) labelEdge
  have same : label = target := literal_injective closed labelIn
    ((labelDerivative_entry ..).mp labelEdge).2.1 (moveFixed.symm.trans moveLiteral)
  simpa only [same] using ((labelDerivative_entry ..).mp labelEdge).2.2

theorem decoded_literal_vertex_bound {order : DefinableGlobalWellOrder V}
    {pool books level decoder actions carrier code tuple label : V}
    (closed : ClosedPool order pool) (index : level ∈ pool) (ordinal : IsOrdinal level) (proper : level ≠ 0)
    (decoding : Decoding pool books level carrier decoder)
    (equivariance : ∀ graph ∈ automorphisms pool books level,
      DecodingCommutes pool books level decoder graph (value actions graph))
    (raw : ∀ graph ∈ automorphisms pool books level,
      value (value actions graph) 0 = atomDerivative pool level graph)
    (descriptor : Descriptor pool books level code tuple) (labelIn : label ∈ Pool.labels pool)
    (entry : (⟨(⟨code, tuple⟩ₖ : V), literal pool label⟩ₖ : V) ∈ decoder) :
    ∃ token ∈ range tuple, label = tokenVertex token ∨ order.relation label (tokenVertex token) := by
  obtain ⟨Q, _, closure, _⟩ := tokenClosure_exists closed index books
    descriptor.tuple.range_finite descriptor.tuple.entries
  have included := decoded_literal_in_closure closed index ordinal proper decoding equivariance raw descriptor labelIn entry closure
  simpa only [tokenVertex_pair] using tokenClosure_vertex_bound closed index
    descriptor.tuple.range_finite descriptor.tuple.entries closure included

theorem decoded_literal_before_label {order : DefinableGlobalWellOrder V}
    {pool books level decoder actions carrier code tuple label parent : V}
    (closed : ClosedPool order pool) (index : level ∈ pool) (ordinal : IsOrdinal level) (proper : level ≠ 0)
    (decoding : Decoding pool books level carrier decoder)
    (equivariance : ∀ graph ∈ automorphisms pool books level,
      DecodingCommutes pool books level decoder graph (value actions graph))
    (raw : ∀ graph ∈ automorphisms pool books level,
      value (value actions graph) 0 = atomDerivative pool level graph)
    (descriptor : Descriptor pool books level code tuple) (labelIn : label ∈ Pool.labels pool)
    (entry : (⟨(⟨code, tuple⟩ₖ : V), literal pool label⟩ₖ : V) ∈ decoder)
    (parentLabel : Pool.IsLabel parent) (slot : Pool.slot parent = (⟨code, tuple⟩ₖ : V)) :
    order.relation label parent := by
  obtain ⟨token, tokenIn, bound⟩ := decoded_literal_vertex_bound closed index ordinal proper
    decoding equivariance raw descriptor labelIn entry
  obtain ⟨i, edge⟩ := mem_range_iff.mp tokenIn
  have tokenBefore : order.relation (tokenVertex token) tuple := by
    simpa only [descriptor.tuple.sequence.znth_eq_of_mem edge] using
      descriptor.tuple.vertex_before order (descriptor.tuple.sequence.lt_lh_of_mem edge)
  have parentAfter := order.trans tokenBefore (Pool.slot_tuple_before order parentLabel slot)
  rcases bound with same | earlier
  · exact same.symm ▸ parentAfter
  · exact order.trans earlier parentAfter

end OpenTuring.SetTheory.Supported
