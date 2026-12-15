module
public import OpenTuring.SetTheory.Supported.TokenClosures

/-! Marked paths are preserved by coordinates and by the actual finite
closure.  Label markers require a strictly earlier point in the path. -/
@[expose] public section

namespace OpenTuring.SetTheory.Supported

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order

def markedDef : SetTheorySemisentence 2 :=
  f“marker token. marker ∈ !kpair.π₂.dfn token ∧
    (!Pool.isLabelDef (!kpair.π₁.dfn token) → ∃ b ∈ !kpair.π₂.dfn token, b ∈ marker)”

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

def Marked (marker token : V) : Prop := marker ∈ tokenPath token ∧
  (Pool.IsLabel (tokenVertex token) → ∃ b ∈ tokenPath token, b ∈ marker)

theorem marked_defines : Defined (fun v : Fin 2 → V => Marked (v 0) (v 1)) markedDef :=
  .mk fun v => by
    simp [markedDef, kpair.π₁.defined.iff, kpair.π₂.defined.iff, Pool.isLabel_defines.iff,
      Marked, tokenVertex, tokenPath]

theorem marked_defined : ℒₛₑₜ-relation[V] (Marked : V → V → Prop) := marked_defines.to_definable

theorem marked_parent_in_tail {pool level parent marker : V} (typed : TokenAt pool level parent)
    (label : Pool.IsLabel (tokenVertex parent)) (marked : Marked marker parent) :
    marker ∈ pathTail (tokenPath parent) := by
  apply (mem_pathTail _ _).mpr
  refine ⟨marked.1, ?_⟩
  obtain ⟨b, bIn, before⟩ := marked.2 label
  have minimum := typed.path.1.minimum_spec (show IsNonempty (tokenPath parent) from ⟨marker, marked.1⟩)
  intro same
  exact mem_irrefl b (minimum.2 b bIn b (same ▸ before))

theorem mergeToken_marked {pool gamma level parent source marker : V}
    (typed : TokenAt pool level parent) (label : Pool.IsLabel (tokenVertex parent))
    (marked : Marked marker parent) (low : TokenAt pool gamma source)
    (nonempty : IsNonempty (pathTail (tokenPath parent)))
    (below : gamma ∈ pathMinimum (pathTail (tokenPath parent))) :
    Marked marker (mergeToken (pathTail (tokenPath parent)) source) := by
  have inTail := marked_parent_in_tail typed label marked
  simp only [Marked, mergeToken_path, mergeToken_vertex]
  refine ⟨?_, ?_⟩
  · exact mem_union_iff.mpr (.inr inTail)
  · intro sourceLabel
    have proper : gamma ≠ 0 := low.label_proper sourceLabel
    have gammaIn := low.path.type_member proper
    have tailMinimum := (typed.path.tail nonempty).1.minimum_spec nonempty
    exact ⟨gamma, mem_union_iff.mpr (.inl gammaIn), tailMinimum.2 marker inTail gamma below⟩

theorem coordinateChildren_marked {order : DefinableGlobalWellOrder V}
    {pool books level parent child marker : V} (closed : ClosedPool order pool) (index : level ∈ pool)
    (marked : Marked marker parent) (member : child ∈ coordinateChildren pool books level parent) :
    Marked marker child := by
  classical
  by_cases coloured : Coloured pool books level parent
  · rw [coordinateChildren_of_coloured coloured] at member
    obtain ⟨_, nonempty, _, below, descriptor⟩ := coloured.parameters
    obtain ⟨typed, length, reads⟩ :=
      coordinateTuple_spec closed index descriptor.tuple coloured.1.path nonempty below
    obtain ⟨i, edge⟩ := mem_range_iff.mp member
    have available : i ∈ lh (colourArguments parent) := length ▸ typed.sequence.lt_lh_of_mem edge
    have childEq : child = mergeToken (pathTail (tokenPath parent)) (znth (colourArguments parent) i) :=
      (typed.sequence.znth_eq_of_mem edge).symm.trans (reads i available)
    rw [childEq]
    exact mergeToken_marked coloured.1 coloured.2.1 marked (descriptor.tuple.entry available) nonempty below
  · rw [coordinateChildren_of_uncoloured coloured] at member
    exact (not_mem_empty member).elim

theorem tokenClosure_marked {order : DefinableGlobalWellOrder V} {pool level seed Q marker : V}
    (closed : ClosedPool order pool) (index : level ∈ pool) (books : V)
    (finite : InternallyFinite seed) (typed : seed ⊆ tokens pool level)
    (closure : TokenClosure pool books level seed Q) (initial : ∀ token ∈ seed, Marked marker token) :
    ∀ token ∈ Q, Marked marker token := by
  refine tokenClosure_preserves closed index books finite typed closure (Marked marker) ?_ initial ?_
  · let _ := marked_defined (V := V)
    definability
  · exact fun _ _ marked _ member => coordinateChildren_marked closed index marked member

theorem raiseToken_marked {pool old level token : V} (typed : TokenAt pool old token)
    (proper : old ≠ 0) (above : old ∈ level) : Marked level (raiseToken token level) := by
  simp only [Marked, raiseToken_path, raiseToken_vertex]
  refine ⟨mem_insert.mpr (.inl rfl), ?_⟩
  intro _
  exact ⟨old, mem_insert.mpr (.inr (typed.path.type_member proper)), above⟩

end OpenTuring.SetTheory.Supported
