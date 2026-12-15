module
public import OpenTuring.SetTheory.Supported.TokenSyntax
public import OpenTuring.SetTheory.Order.ClosedPoolSequences
public import OpenTuring.SetTheory.Order.FiniteEnumeration
public import OpenTuring.SetTheory.Coding.FormulaWords

/-! Internally finite token tuples and their path/sort signatures.
Repeated tokens are allowed; no external finite enumeration is used. -/
@[expose] public section

namespace OpenTuring.SetTheory.Supported

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Coding.FormulaWords

def tokenTupleDef : SetTheorySemisentence 3 :=
  “pool level tuple. ∃ domain, !tokensDef domain pool level ∧ !tupleUniverseDef domain tuple”

def sameSignatureDef : SetTheorySemisentence 2 :=
  f“first second. !lh.dfn first = !lh.dfn second ∧ ∀ i ∈ !lh.dfn first,
    !kpair.π₂.dfn (!znth.dfn first i) = !kpair.π₂.dfn (!znth.dfn second i) ∧
      (!Pool.isAtomDef (!kpair.π₁.dfn (!znth.dfn first i)) ↔
        !Pool.isAtomDef (!kpair.π₁.dfn (!znth.dfn second i)))”

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

def TokenTuple (pool level tuple : V) : Prop := tuple ∈ tupleUniverse (tokens pool level)

def SameSignature (first second : V) : Prop := lh first = lh second ∧
  ∀ i ∈ lh first, tokenPath (znth first i) = tokenPath (znth second i) ∧
    (Pool.IsAtom (tokenVertex (znth first i)) ↔ Pool.IsAtom (tokenVertex (znth second i)))

theorem tokenTuple_defines :
    Defined (fun v : Fin 3 → V => TokenTuple (v 0) (v 1) (v 2)) tokenTupleDef :=
  .mk fun v => by simp [tokenTupleDef, tokensDef_defines.iff, tupleUniverse_defines.iff, TokenTuple]

theorem sameSignature_defines :
    Defined (fun v : Fin 2 → V => SameSignature (v 0) (v 1)) sameSignatureDef :=
  .mk fun v => by
    simp [sameSignatureDef, lh.defined.iff, znth.defined.iff, kpair.π₁.defined.iff, kpair.π₂.defined.iff,
      Pool.isAtom_defines.iff, SameSignature, tokenPath, tokenVertex]

theorem tokenTuple_defined : ℒₛₑₜ-relation₃[V] (TokenTuple : V → V → V → Prop) := tokenTuple_defines.to_definable
theorem sameSignature_defined : ℒₛₑₜ-relation[V] (SameSignature : V → V → Prop) := sameSignature_defines.to_definable

namespace TokenTuple

theorem sequence {pool level tuple : V} (formed : TokenTuple pool level tuple) : Seq tuple :=
  ((mem_tupleUniverse _ _).mp formed).1

theorem length_natural {pool level tuple : V} (formed : TokenTuple pool level tuple) : lh tuple ∈ (ω : V) :=
  ((mem_tupleUniverse _ _).mp formed).2.1

theorem entries {pool level tuple : V} (formed : TokenTuple pool level tuple) : range tuple ⊆ tokens pool level :=
  ((mem_tupleUniverse _ _).mp formed).2.2

theorem entry {pool level tuple index : V} (formed : TokenTuple pool level tuple) (inside : index ∈ lh tuple) :
    TokenAt pool level (znth tuple index) :=
  (mem_tokens pool level _).mp (formed.entries _ (mem_range_iff.mpr ⟨index, formed.sequence.znth inside⟩))

theorem range_finite {pool level tuple : V} (formed : TokenTuple pool level tuple) : InternallyFinite (range tuple) :=
  InternallyFinite.range formed.sequence formed.length_natural

theorem in_closedPool {order : DefinableGlobalWellOrder V} {pool level tuple : V}
    (closed : ClosedPool order pool) (formed : TokenTuple pool level tuple) : tuple ∈ pool :=
  closed.sequence formed.sequence formed.length_natural
    (fun token member => ((mem_tokens pool level token).mp (formed.entries token member)).in_closedPool closed)

theorem of_entries {pool level tuple : V} (sequence : Seq tuple) (short : lh tuple ∈ (ω : V))
    (entries : ∀ i ∈ lh tuple, TokenAt pool level (znth tuple i)) : TokenTuple pool level tuple := by
  apply (mem_tupleUniverse _ _).mpr
  refine ⟨sequence, short, ?_⟩
  intro token member
  obtain ⟨i, edge⟩ := mem_range_iff.mp member
  have typed := entries i (sequence.lt_lh_of_mem edge)
  rw [sequence.znth_eq_of_mem edge] at typed
  exact (mem_tokens pool level token).mpr typed

theorem enumeration {pool level support : V} (finite : InternallyFinite support)
    (typed : support ⊆ tokens pool level) : ∃ tuple, TokenTuple pool level tuple ∧ range tuple = support := by
  obtain ⟨tuple, sequence, short, onto⟩ := finite.enumeration
  exact ⟨tuple, (mem_tupleUniverse _ _).mpr ⟨sequence, short, onto.symm ▸ typed⟩, onto⟩

end TokenTuple

namespace SameSignature

theorem refl (tuple : V) : SameSignature tuple tuple := ⟨rfl, fun _ _ => ⟨rfl, Iff.rfl⟩⟩

theorem symm {first second : V} (same : SameSignature first second) : SameSignature second first := by
  refine ⟨same.1.symm, fun i member => ?_⟩
  have read := same.2 i (same.1.symm ▸ member)
  exact ⟨read.1.symm, read.2.symm⟩

theorem trans {first middle last : V} (left : SameSignature first middle) (right : SameSignature middle last) :
    SameSignature first last := by
  refine ⟨left.1.trans right.1, fun i member => ?_⟩
  have firstRead := left.2 i member
  have secondRead := right.2 i (left.1 ▸ member)
  exact ⟨firstRead.1.trans secondRead.1, firstRead.2.trans secondRead.2⟩

end SameSignature
end OpenTuring.SetTheory.Supported
