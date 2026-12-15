module
public import OpenTuring.SetTheory.Classes.TupleSplit
public import OpenTuring.SetTheory.Coding.BoundedSatisfaction

/-! An actual internal membership isomorphism preserves every internally
coded formula. The induction ranges over the model's own node ordinals,
so the result covers externally nonstandard words and parameter tuples. -/
@[expose] public section
namespace OpenTuring.SetTheory.Classes
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem ReadsTuple.target_tuple {source target graph args images arity : V}
    (reads : ReadsTuple graph args images) (function : graph ∈ target ^ source)
    (input : Tuple source args arity) : Tuple target images arity := by
  refine ⟨reads.sequence,reads.length.trans input.2.1,?_⟩
  intro y member
  obtain ⟨i,entry⟩ := mem_range_iff.mp member
  have inside : i ∈ lh args := reads.length ▸ reads.sequence.lt_lh_of_mem entry
  have same : znth images i = y := reads.sequence.znth_eq_of_mem entry
  exact same ▸ (mem_of_mem_functions function (reads.each i inside)).2

private theorem isomorphism_node_defined (source target graph word : V) :
    ℒₛₑₜ-predicate[V] (fun i => i ∈ lh word → ∀args, Tuple source args (nodeArity word i) →
      ∀images, ReadsTuple graph args images →
        (Satisfies source word i args ↔ Satisfies target word i images)) := by
  have tuples := (tuple_defines (V := V)).to_definable
  have arity := nodeArity_defined (V := V)
  have reads := (readsTuple_defines (V := V)).to_definable
  have truth := (satisfies_defines (V := V)).to_definable
  definability

/-- Functionality, surjectivity and exact atomic reflection are sufficient;
neither the source nor the target set has to be transitive. -/
theorem satisfaction_of_graph_isomorphism {source target graph : V}
    (function : graph ∈ target ^ source) (onto : range graph = target)
    (reflects : ∀a b x y, (⟨a,x⟩ₖ : V) ∈ graph → (⟨b,y⟩ₖ : V) ∈ graph →
      (a = b ↔ x = y) ∧ (a ∈ b ↔ x ∈ y)) : PreservesSatisfaction source target graph := by
  intro word formed i inside args params images reads
  have each : ∀j : Ordinal V, j.val ∈ lh word → ∀args,
      Tuple source args (nodeArity word j.val) → ∀images, ReadsTuple graph args images →
        (Satisfies source word j.val args ↔ Satisfies target word j.val images) := by
    apply transfinite_induction _ (isomorphism_node_defined source target graph word)
    intro j earlier jIn values tuple mapped maps
    have shape := formed.2.2 j.val jIn
    have targetTuple := maps.target_tuple function tuple
    have higher (k : V) (before : k ∈ j.val) : k ∈ lh word :=
      (isOrdinal_lh word).toIsTransitive.transitive _ jIn _ before
    have prior (k : V) (before : k ∈ j.val) :=
      earlier (IsOrdinal.of_mem before).toOrdinal before (higher k before)
    rcases shape.2 with ⟨op,first,second⟩ | ⟨op,first,second⟩ | op |
      ⟨op,first,second,firstArity,secondArity⟩ | ⟨op,first,bodyArity⟩ |
      ⟨op,first,bound,bodyArity⟩
    · rw [Satisfies.leaf formed jIn tuple (fun _ => NodeSatisfies.atomic_mem op),
        Satisfies.leaf formed jIn targetTuple (fun _ => NodeSatisfies.atomic_mem op)]
      exact (reflects _ _ _ _ (maps.each _ (tuple.2.1.symm ▸ first))
        (maps.each _ (tuple.2.1.symm ▸ second))).2
    · rw [Satisfies.leaf formed jIn tuple (fun _ => NodeSatisfies.atomic_eq op),
        Satisfies.leaf formed jIn targetTuple (fun _ => NodeSatisfies.atomic_eq op)]
      exact (reflects _ _ _ _ (maps.each _ (tuple.2.1.symm ▸ first))
        (maps.each _ (tuple.2.1.symm ▸ second))).1
    · exact (Satisfies.leaf formed jIn tuple (fun _ => NodeSatisfies.falsity op)).trans
        (Satisfies.leaf formed jIn targetTuple (fun _ => NodeSatisfies.falsity op)).symm
    · rw [Satisfies.implication formed jIn tuple op,Satisfies.implication formed jIn targetTuple op]
      exact (prior _ first values (firstArity.symm ▸ tuple) mapped maps).imp
        (prior _ second values (secondArity.symm ▸ tuple) mapped maps)
    · rw [Satisfies.existential formed jIn tuple op,Satisfies.existential formed jIn targetTuple op]
      constructor
      · rintro ⟨x,xIn,holds⟩
        obtain ⟨y,yIn,entry⟩ := exists_of_mem_function function x xIn
        exact ⟨y,yIn,(prior _ first _ (bodyArity.symm ▸ tuple.append xIn) _
          (TupleSplit.reads_append maps tuple.1 entry)).mp holds⟩
      · rintro ⟨y,yIn,holds⟩
        obtain ⟨x,entry⟩ := mem_range_iff.mp (onto.symm ▸ yIn)
        have xIn := (mem_of_mem_functions function entry).1
        exact ⟨x,xIn,(prior _ first _ (bodyArity.symm ▸ tuple.append xIn) _
          (TupleSplit.reads_append maps tuple.1 entry)).mpr holds⟩
    · rw [Satisfies.boundedExistential formed jIn tuple op,
        Satisfies.boundedExistential formed jIn targetTuple op]
      have boundEntry := maps.each _ (tuple.2.1.symm ▸ bound)
      constructor
      · rintro ⟨x,xIn,below,holds⟩
        obtain ⟨y,yIn,entry⟩ := exists_of_mem_function function x xIn
        exact ⟨y,yIn,((reflects _ _ _ _ entry boundEntry).2).mp below,
          (prior _ first _ (bodyArity.symm ▸ tuple.append xIn) _
            (TupleSplit.reads_append maps tuple.1 entry)).mp holds⟩
      · rintro ⟨y,yIn,below,holds⟩
        obtain ⟨x,entry⟩ := mem_range_iff.mp (onto.symm ▸ yIn)
        have xIn := (mem_of_mem_functions function entry).1
        exact ⟨x,xIn,((reflects _ _ _ _ entry boundEntry).2).mpr below,
          (prior _ first _ (bodyArity.symm ▸ tuple.append xIn) _
            (TupleSplit.reads_append maps tuple.1 entry)).mpr holds⟩
  let _ := isOrdinal_lh word
  exact each (IsOrdinal.of_mem inside).toOrdinal inside args params images reads

end OpenTuring.SetTheory.Classes
