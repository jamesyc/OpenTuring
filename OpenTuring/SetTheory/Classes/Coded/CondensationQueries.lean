module
public import OpenTuring.SetTheory.Classes.ConstructibleCardinality
public import OpenTuring.SetTheory.Recursion.FiniteWitnessHull

/-! A finite list of uniform witness requests for the constructible hull
argument.  Coded satisfaction is evaluated in named set structures. -/
@[expose] public section

namespace OpenTuring.SetTheory.Classes

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.SetTheory.RelativeHierarchy
open OpenTuring.SetTheory.Graphs

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

def SatisfactionSubset (d word index args subset : V) : Prop :=
  ∀ x, x ∈ subset ↔ x ∈ d ∧ Satisfies d word index (args ⁀' x)

theorem satisfactionSubset_defined :
    ℒₛₑₜ-relation₅[V] (SatisfactionSubset : V → V → V → V → V → Prop) := by
  have truth := (satisfies_defines (V := V)).to_definable
  unfold SatisfactionSubset
  definability

theorem satisfactionSubset_exists (d word index args : V) :
    ∃ subset, SatisfactionSubset d word index args subset := by
  have truth := (satisfies_defines (V := V)).to_definable
  let predicate (x : V) := Satisfies d word index (args ⁀' x)
  have defined : ℒₛₑₜ-predicate[V] predicate := by unfold predicate; definability
  exact ⟨sep d predicate defined, fun _ => mem_sep_iff⟩

def DefinitionDescriptor (d subset descriptor : V) : Prop :=
  let word := kpair.π₁ descriptor
  let index := kpair.π₁ (kpair.π₂ descriptor)
  let args := kpair.π₂ (kpair.π₂ descriptor)
  word ∈ formulaRecordTuples V ∧ IsFormulaWord word ∧ index ∈ lh word ∧
    args ∈ tupleUniverse d ∧ nodeArity word index = SetTheory.succ (lh args) ∧
      SatisfactionSubset d word index args subset

theorem definitionDescriptor_defined :
    ℒₛₑₜ-relation₃[V] (DefinitionDescriptor : V → V → V → Prop) := by
  have words := (formulaWord_defines (V := V)).to_definable
  have tuples := (tupleUniverseValue_defines (V := V)).to_definable
  have arities := nodeArity_defined (V := V)
  have truth := (satisfies_defines (V := V)).to_definable
  unfold DefinitionDescriptor SatisfactionSubset
  definability

theorem definitionDescriptor_exists {d subset : V} (inside : subset ∈ definableSubsets d) :
    ∃ descriptor, DefinitionDescriptor d subset descriptor := by
  obtain ⟨word, wordIn, formed, index, indexIn, args, argsIn, arity, reads⟩ :=
    descriptors_of_record_tuples (subset_refl (formulaRecordTuples V)) inside
  refine ⟨⟨word, index, args⟩ₖ, ?_⟩
  simp only [DefinitionDescriptor, kpair.π₁_kpair, kpair.π₂_kpair]
  refine ⟨wordIn, formed, indexIn, argsIn, arity, ?_⟩
  intro x
  have included := ((mem_definableSubsets subset d).mp inside).1
  exact ⟨fun h => ⟨included x h, (reads x (included x h)).mp h⟩,
    fun h => (reads x h.1).mpr h.2⟩

def CondensationQuery : Fin 14 → V → V → Prop := ![
  fun args out => out = ({znth args 0, znth args 1} : V),
  fun args out => out = ⋃ˢ (znth args 0),
  fun args out => out = (znth args 0 ⁀' znth args 1),
  fun args out => out = kpair.π₁ (znth args 0),
  fun args out => out = kpair.π₂ (znth args 0),
  fun args out => out = SetTheory.succ (znth args 0),
  fun args out => ¬(out ∈ znth args 0 ↔ out ∈ znth args 1),
  fun args out => out = relativeConstructibleStage (∅ : V) (znth args 0),
  fun args out => IsOrdinal out ∧ znth args 0 ∈ relativeConstructibleStage (∅ : V) out,
  fun args out => out ∈ znth args 1 ∧ znth args 0 ∈ relativeConstructibleStage (∅ : V) out,
  fun args out => out ∈ znth args 0 ∧
    Satisfies (znth args 0) (znth args 1) (znth args 2) (znth args 3 ⁀' out),
  fun args out => DefinitionDescriptor (znth args 0) (znth args 1) out,
  fun args out => SatisfactionSubset (znth args 0) (znth args 1) (znth args 2) (znth args 3) out,
  fun args out => out = znth (znth args 0) (znth args 1)]

theorem condensationQuery_defined (i : Fin 14) : ℒₛₑₜ-relation[V] (CondensationQuery (V := V) i) := by
  have stage := (relativeConstructibleStage_defines (V := V)).to_definable
  have truth := (satisfies_defines (V := V)).to_definable
  have descriptors := definitionDescriptor_defined (V := V)
  have subsets := satisfactionSubset_defined (V := V)
  fin_cases i <;> dsimp [CondensationQuery] <;> definability

end OpenTuring.SetTheory.Classes
