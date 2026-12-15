module
public import OpenTuring.SetTheory.Supported.ColouredExtension
public import OpenTuring.SetTheory.Supported.SmallBoundaries

/-! The precise lower-code bound needed for conjugation into a smaller
closed pool.  Raw coordinate codes satisfy the bound directly; proper
codes use the supplied earlier-stage code-set inclusion. -/
@[expose] public section

namespace OpenTuring.SetTheory.Supported

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Graphs

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

def LowerCodesIn (small books level : V) : Prop :=
  ∀ gamma ∈ level, gamma ≠ 0 → ∀ code ∈ value books gamma, code ∈ small

theorem lowerCodesIn_defined : ℒₛₑₜ-relation₃[V] (LowerCodesIn : V → V → V → Prop) := by
  unfold LowerCodesIn
  definability

theorem Coloured.source_below {pool books level token : V} (coloured : Coloured pool books level token) :
    colourSource token ∈ level := by
  obtain ⟨_, nonempty, _, below, _⟩ := coloured.parameters
  have minimumIn := (coloured.1.path.1.difference.minimum_spec nonempty).1
  exact coloured.1.path.member_subset (mem_sdiff_iff.mp minimumIn).1 _ below

theorem Coloured.minimum_in_small {order : DefinableGlobalWellOrder V}
    {small pool books level token : V} (closed : ClosedPool order small) (index : level ∈ small)
    (coloured : Coloured pool books level token) : pathMinimum (tokenPath token) ∈ small := by
  obtain ⟨_, nonempty, _, _, _⟩ := coloured.parameters
  have tailMember := (coloured.1.path.1.difference.minimum_spec nonempty).1
  have populated : IsNonempty (tokenPath token) := ⟨_, (mem_sdiff_iff.mp tailMember).1⟩
  exact closed.transitive.transitive _ (coloured.1.path.in_closedPool closed index) _
    (coloured.1.path.1.minimum_spec populated).1

theorem Descriptor.code_in_small {order : DefinableGlobalWellOrder V}
    {small pool books level gamma code tuple : V} (closed : ClosedPool order small)
    (codes : LowerCodesIn small books level) (below : gamma ∈ level)
    (descriptor : Descriptor pool books gamma code tuple) : code ∈ small := by
  rcases descriptor.2 with raw | proper
  · have lengthIn := closed.natural descriptor.tuple.length_natural
    have indexIn := closed.transitive.transitive _ lengthIn _ raw.2.2
    exact raw.2.1.symm ▸ closed.orderedPair lengthIn indexIn
  · exact codes gamma below proper.1 code proper.2.1

theorem recoveredTuple_small {order : DefinableGlobalWellOrder V}
    {small pool gamma level parent source target : V}
    (closed : ClosedPool order pool) (index : level ∈ pool)
    (smallClosed : ClosedPool order small) (gammaIn : gamma ∈ small)
    (formed : TokenTuple pool gamma source) (high : PathAt parent level)
    (nonempty : IsNonempty (pathTail parent)) (below : gamma ∈ pathMinimum (pathTail parent))
    (targetType : TokenTuple pool level target) (targetSmall : TokenTuple small level target)
    (signature : SameSignature (coordinateTuple pool gamma (pathTail parent) source) target) :
    TokenTuple small gamma (recoverTuple (pathTail parent) target) := by
  obtain ⟨recovered, _, length, reads⟩ :=
    recoverTuple_signature_spec closed index formed high nonempty below targetType signature
  apply TokenTuple.of_entries recovered.sequence recovered.length_natural
  intro i available
  have targetIndex := length ▸ available
  have vertices : tokenVertex (znth (recoverTuple (pathTail parent) target) i) = tokenVertex (znth target i) := by
    rw [reads i targetIndex, recoverToken_vertex]
  exact (recovered.entry available).restrict smallClosed gammaIn
    (vertices.symm ▸ (targetSmall.entry targetIndex).vertex_in)

end OpenTuring.SetTheory.Supported
