module
public import OpenTuring.SetTheory.Recursion.FinitaryHull
public import OpenTuring.SetTheory.Classes.ConstructibleCardinality

/-! A small hull closed under witnesses for every internal formula code.
Formula normalization keeps the set of operation labels small. -/
@[expose] public section

namespace OpenTuring.SetTheory.Classes

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.SetTheory.Graphs
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Recursion

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

def SkolemClosed (ambient hull : V) : Prop :=
  ∀ word, IsFormulaWord word → ∀ i ∈ lh word, ∀ args ∈ tupleUniverse hull,
    (∃ y ∈ ambient, Satisfies ambient word i (args ⁀' y)) →
      ∃ y ∈ hull, Satisfies ambient word i (args ⁀' y)

theorem skolemClosed_defined : ℒₛₑₜ-relation[V] (SkolemClosed : V → V → Prop) := by
  have words := (formulaWord_defines (V := V)).to_definable
  have tuples := (tupleUniverseValue_defines (V := V)).to_definable
  have truth := (satisfies_defines (V := V)).to_definable
  unfold SkolemClosed
  definability

def SkolemQuery (ambient query output : V) : Prop :=
  output ∈ ambient ∧ Satisfies ambient (kpair.π₁ (kpair.π₁ query))
    (kpair.π₂ (kpair.π₁ query)) ((kpair.π₂ query) ⁀' output)

theorem skolemQuery_defined (ambient : V) :
    ℒₛₑₜ-relation[V] (SkolemQuery ambient) := by
  have truth := (satisfies_defines (V := V)).to_definable
  unfold SkolemQuery
  definability

/-- An infinite cardinal bound for the seed also bounds its witness hull.
All finite tuples and formula words are those of the ambient model. -/
theorem skolem_hull_exists (order : DefinableGlobalWellOrder V) {ambient seed k : V}
    (ordinal : IsOrdinal k) (infinite : (ω : V) ⊆ k) (zero : (∅ : V) ∈ ambient)
    (seedIn : seed ⊆ ambient) (seedSmall : seed ≤# k) :
    ∃ hull, seed ⊆ hull ∧ hull ⊆ ambient ∧ hull ≤# k ∧ SkolemClosed ambient hull := by
  let labels := formulaRecordTuples V ×ˢ (ω : V)
  have labelBound : labels ≤# k :=
    (cardLE_prod (formulaRecordTuples_cardLE order ordinal infinite)
      (cardLE_of_subset infinite)).trans (infinite_ordinal_square ordinal infinite).le
  let operation := order.select (SkolemQuery ambient) (skolemQuery_defined ambient)
  have operationDef : ℒₛₑₜ-function₁[V] operation := order.select_defined (skolemQuery_defined ambient)
  have bounded (query : V) : operation query ∈ ambient := by
    rcases order.select_selection (skolemQuery_defined ambient) query with found | absent
    · exact found.1.1
    · simpa only [operation, absent.2] using zero
  obtain ⟨hull, seedSubset, hullSubset, small, closed⟩ := finitary_hull_exists order ordinal infinite
    operation operationDef labelBound seedSmall seedIn (fun _ _ _ _ => bounded _)
  refine ⟨hull, seedSubset, hullSubset, small, ?_⟩
  intro word formed i index args argsIn inhabited
  obtain ⟨clean, cleanIn, well, length, _, _, agrees⟩ := normalize_formula_word formed
  have natural : i ∈ (ω : V) := (IsTransitive.ω (V := V)).transitive (lh word) formed.2.1 i index
  let label : V := ⟨clean, i⟩ₖ
  let query : V := ⟨label, args⟩ₖ
  have queryPopulated : ∃ y, SkolemQuery ambient query y := by
    obtain ⟨y, yIn, trueAt⟩ := inhabited
    refine ⟨y, ?_⟩
    simpa only [SkolemQuery, query, label, kpair.π₁_kpair, kpair.π₂_kpair] using
      And.intro yIn ((agrees ambient i (args ⁀' y)).mpr trueAt)
  have selected : SkolemQuery ambient query (operation query) :=
    order.select_spec (skolemQuery_defined ambient) query queryPopulated
  have member : operation query ∈ hull := closed label
    (mem_prod_iff.mpr ⟨clean, cleanIn, i, natural, rfl⟩) args argsIn
  refine ⟨operation query, member, ?_⟩
  apply (agrees ambient i (args ⁀' operation query)).mp
  simpa only [SkolemQuery, query, label, kpair.π₁_kpair, kpair.π₂_kpair] using selected.2

end OpenTuring.SetTheory.Classes
