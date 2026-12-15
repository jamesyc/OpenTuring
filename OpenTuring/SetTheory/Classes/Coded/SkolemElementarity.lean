module
public import OpenTuring.SetTheory.Classes.Coded.SkolemHull
public import OpenTuring.SetTheory.Coding.FoundationFormulaEncoding

/-! Witness closure preserves truth for all internal formula words, including
nonstandard words and internally finite parameter tuples. -/
@[expose] public section

namespace OpenTuring.SetTheory.Classes

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem SkolemClosed.bounded {ambient hull word i args n bound : V}
    (closed : SkolemClosed ambient hull) (contained : hull ⊆ ambient)
    (body : FormulaNodeAt word i (succ n)) (nNat : n ∈ (ω : V))
    (params : Tuple hull args n) (boundSlot : bound ∈ n)
    (existsWitness : ∃ y ∈ ambient, y ∈ znth args bound ∧ Satisfies ambient word i (args ⁀' y)) :
    ∃ y ∈ hull, y ∈ znth args bound ∧ Satisfies ambient word i (args ⁀' y) := by
  obtain ⟨atom, atomTruth⟩ := FormulaNodeAt.append_mem body.formed (ω_succ_closed nNat)
    (mem_succ_self n) (mem_succ_iff.mpr (.inr boundSlot))
  let extended := word ⁀' nodeRecord (succ n) 0 n bound
  have front : FormulaPrefix word extended := FormulaPrefix.append _ _ body.formed.1
  obtain ⟨joined, index, _, joinedNode, joinedTruth⟩ :=
    conjunction (node_transfer front atom.formed body) atom
  have ambientParams : Tuple ambient args n :=
    ⟨params.1, params.2.1, subset_trans params.2.2 contained⟩
  have truth (y : V) (yIn : y ∈ ambient) :
      Satisfies ambient joined index (args ⁀' y) ↔
        Satisfies ambient word i (args ⁀' y) ∧ y ∈ znth args bound := by
    rw [joinedTruth ambient _ (ambientParams.append yIn),
      ← front.satisfaction body.formed atom.formed body.indexMem,
      atomTruth (ambientParams.append yIn)]
    have last := (params.1.seqCons y).znth_eq_of_mem (Seq.mem_seqCons args y)
    have old : bound ∈ lh args := params.2.1.symm ▸ boundSlot
    have earlier := (params.1.seqCons y).znth_eq_of_mem
      ((Seq.mem_seqCons_iff_of_lt old).mpr (params.1.znth old))
    rw [params.2.1] at last
    rw [last, earlier]
  have populated : ∃ y ∈ ambient, Satisfies ambient joined index (args ⁀' y) := by
    obtain ⟨y, yIn, bounded, holds⟩ := existsWitness
    exact ⟨y, yIn, (truth y yIn).mpr ⟨holds, bounded⟩⟩
  have tupleIn : args ∈ tupleUniverse hull := (mem_tupleUniverse _ _).mpr
    ⟨params.1, params.2.1.symm ▸ nNat, params.2.2⟩
  obtain ⟨y, yIn, holds⟩ := closed joined joinedNode.formed index joinedNode.indexMem args tupleIn populated
  have result := (truth y (contained y yIn)).mp holds
  exact ⟨y, yIn, result.2, result.1⟩

def ElementarySubset (ambient hull : V) : Prop :=
  hull ⊆ ambient ∧ ∀ word, IsFormulaWord word → ∀ i ∈ lh word,
    ∀ args, Tuple hull args (nodeArity word i) →
      (Satisfies hull word i args ↔ Satisfies ambient word i args)

theorem elementarySubset_defined : ℒₛₑₜ-relation[V] (ElementarySubset : V → V → Prop) := by
  have words := (formulaWord_defines (V := V)).to_definable
  have tuples := (tuple_defines (V := V)).to_definable
  have arity := nodeArity_defined (V := V)
  have truth := (satisfies_defines (V := V)).to_definable
  unfold ElementarySubset
  definability

private theorem elementarity_node_defined (ambient hull word : V) :
    ℒₛₑₜ-predicate[V] (fun i => i ∈ lh word → ∀ args, Tuple hull args (nodeArity word i) →
      (Satisfies hull word i args ↔ Satisfies ambient word i args)) := by
  have tuples := (tuple_defines (V := V)).to_definable
  have arity := nodeArity_defined (V := V)
  have truth := (satisfies_defines (V := V)).to_definable
  definability

/-- The induction here is internal ordinal induction on node indices. -/
theorem SkolemClosed.elementary {ambient hull : V}
    (closed : SkolemClosed ambient hull) (contained : hull ⊆ ambient) :
    ElementarySubset ambient hull := by
  refine ⟨contained, ?_⟩
  intro word formed i inside args params
  have each : ∀ j : Ordinal V, j.val ∈ lh word → ∀ args,
      Tuple hull args (nodeArity word j.val) →
        (Satisfies hull word j.val args ↔ Satisfies ambient word j.val args) := by
    apply transfinite_induction _ (elementarity_node_defined ambient hull word)
    intro j earlier jIn values tuple
    have shape := formed.2.2 j.val jIn
    have ambientTuple : Tuple ambient values (nodeArity word j.val) :=
      ⟨tuple.1, tuple.2.1, subset_trans tuple.2.2 contained⟩
    have higher (k : V) (before : k ∈ j.val) : k ∈ lh word :=
      (isOrdinal_lh word).toIsTransitive.transitive _ jIn _ before
    have prior (k : V) (before : k ∈ j.val) :=
      earlier (IsOrdinal.of_mem before).toOrdinal before (higher k before)
    have tupleIn : values ∈ tupleUniverse hull := (mem_tupleUniverse _ _).mpr
      ⟨tuple.1, tuple.2.1.symm ▸ shape.1, tuple.2.2⟩
    rcases shape.2 with ⟨op, _, _⟩ | ⟨op, _, _⟩ | op |
      ⟨op, first, second, firstArity, secondArity⟩ | ⟨op, first, bodyArity⟩ |
      ⟨op, first, bound, bodyArity⟩
    · exact (Satisfies.leaf formed jIn tuple (fun _ => NodeSatisfies.atomic_mem op)).trans
        (Satisfies.leaf formed jIn ambientTuple (fun _ => NodeSatisfies.atomic_mem op)).symm
    · exact (Satisfies.leaf formed jIn tuple (fun _ => NodeSatisfies.atomic_eq op)).trans
        (Satisfies.leaf formed jIn ambientTuple (fun _ => NodeSatisfies.atomic_eq op)).symm
    · exact (Satisfies.leaf formed jIn tuple (fun _ => NodeSatisfies.falsity op)).trans
        (Satisfies.leaf formed jIn ambientTuple (fun _ => NodeSatisfies.falsity op)).symm
    · rw [Satisfies.implication formed jIn tuple op, Satisfies.implication formed jIn ambientTuple op]
      exact (prior _ first values (firstArity.symm ▸ tuple)).imp
        (prior _ second values (secondArity.symm ▸ tuple))
    · rw [Satisfies.existential formed jIn tuple op, Satisfies.existential formed jIn ambientTuple op]
      constructor
      · rintro ⟨y, yIn, holds⟩
        exact ⟨y, contained y yIn, (prior _ first _ (bodyArity.symm ▸ tuple.append yIn)).mp holds⟩
      · intro inhabited
        obtain ⟨y, yIn, holds⟩ := closed word formed _ (higher _ first) values tupleIn inhabited
        exact ⟨y, yIn, (prior _ first _ (bodyArity.symm ▸ tuple.append yIn)).mpr holds⟩
    · obtain ⟨hullTable, hullTruth⟩ := evaluation_exists hull formed
      obtain ⟨ambientTable, ambientTruth⟩ := evaluation_exists ambient formed
      rw [Satisfies.iff_mem formed hullTruth, Satisfies.iff_mem formed ambientTruth,
        hullTruth.on_tuple formed jIn tuple, ambientTruth.on_tuple formed jIn ambientTuple,
        NodeSatisfies.boundedExistential op, NodeSatisfies.boundedExistential op]
      constructor
      · rintro ⟨y, yIn, bounded, holds⟩
        refine ⟨y, contained y yIn, bounded, ?_⟩
        apply (Satisfies.iff_mem formed ambientTruth).mp
        apply (prior _ first _ (bodyArity.symm ▸ tuple.append yIn)).mp
        exact (Satisfies.iff_mem formed hullTruth).mpr holds
      · intro inhabited
        have witnesses : ∃ y ∈ ambient, y ∈ znth values (secondOperand word j.val) ∧
            Satisfies ambient word (firstOperand word j.val) (values ⁀' y) := by
          obtain ⟨y, yIn, bounded, holds⟩ := inhabited
          exact ⟨y, yIn, bounded, (Satisfies.iff_mem formed ambientTruth).mpr holds⟩
        obtain ⟨y, yIn, bounded, holds⟩ := closed.bounded contained
          ⟨formed, higher _ first, bodyArity⟩ shape.1 tuple bound witnesses
        refine ⟨y, yIn, bounded, ?_⟩
        apply (Satisfies.iff_mem formed hullTruth).mp
        exact (prior _ first _ (bodyArity.symm ▸ tuple.append yIn)).mpr holds
  let _ := isOrdinal_lh word
  exact each (IsOrdinal.of_mem inside).toOrdinal inside args params

end OpenTuring.SetTheory.Classes
