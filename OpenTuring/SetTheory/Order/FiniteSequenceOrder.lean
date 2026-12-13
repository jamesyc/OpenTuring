module
public import OpenTuring.SetTheory.Recursion.FoundationSequences
public import OpenTuring.SetTheory.Collapse.OrdinalOrder
public import OpenTuring.SetTheory.Graphs.FunctionFamilies

public section


open OpenTuring.SetTheory.Recursion (seq_function_into)

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.SetTheory.Collapse

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

open OpenTuring.SetTheory.Graphs (historySpace mem_historySpace)

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- The first differing coordinate orders two sequences of the same
length. Coordinates and values are the model's own ordinals. -/
def LexSequence (length f g : V) : Prop :=
  ∃ i ∈ length, znth f i ∈ znth g i ∧ ∀ j ∈ i, znth f j = znth g j

private def lexSequenceDef : SetTheorySemisentence 3 :=
  “n f g. ∃ i ∈ n, ∃ a b, !znth.dfn a f i ∧ !znth.dfn b g i ∧ a ∈ b ∧
    ∀ j ∈ i, ∃ x, !znth.dfn x f j ∧ !znth.dfn x g j”

private theorem lexSequence_defines : ℒₛₑₜ-relation₃[V] LexSequence via lexSequenceDef :=
  .mk fun v => by
    simp [lexSequenceDef, LexSequence, znth.defined.iff,
      Matrix.comp_vecCons', Function.comp_def, Matrix.vec_single_eq_const, eq_comm]
    constructor <;> rintro ⟨i, inside, less, agrees⟩ <;>
      exact ⟨i, inside, less, fun j earlier => (agrees j earlier).symm⟩

theorem lex_sequence_definable : ℒₛₑₜ-relation₃[V] (LexSequence : V → V → V → Prop) :=
  lexSequence_defines.to_definable

private theorem seq_of_function {Y n f : V} (ordinal : IsOrdinal n) (function : f ∈ Y ^ n) : Seq f :=
  ⟨IsFunction.of_mem function, n, domain_eq_of_mem_function function, ordinal⟩

private theorem nth_in_range {Y n f i : V} (ord : IsOrdinal n) (function : f ∈ Y ^ n) (inside : i ∈ n) :
    (⟨i, znth f i⟩ₖ : V) ∈ f ∧ znth f i ∈ Y := by
  have seq := seq_of_function ord function
  have edge := seq.znth ((seq.lh_eq_of (domain_eq_of_mem_function function)).symm ▸ inside)
  exact ⟨edge, (mem_of_mem_functions function edge).2⟩

private theorem restrict_space {Y n m f : V} (nOrd : IsOrdinal n) (mOrd : IsOrdinal m) (sub : n ⊆ m)
    (function : f ∈ Y ^ m) : (f ↾ n) ∈ Y ^ n := by
  letI : IsOrdinal n := nOrd
  have seq := seq_of_function mOrd function
  have subset : n ⊆ lh f := (seq.lh_eq_of (domain_eq_of_mem_function function)).symm ▸ sub
  have bounded : range (f ↾ n) ⊆ Y := by
    intro y inside
    obtain ⟨i, edge⟩ := mem_range_iff.mp inside
    exact (mem_of_mem_functions function (kpair_mem_restrict_iff.mp edge).1).2
  simpa only [seq.lh_restrict subset] using seq_function_into (seq.restrict subset) bounded

private theorem restrict_nth {Y n m f i : V} (nOrd : IsOrdinal n) (mOrd : IsOrdinal m) (sub : n ⊆ m)
    (function : f ∈ Y ^ m) (inside : i ∈ n) : znth (f ↾ n) i = znth f i := by
  have seq := seq_of_function nOrd (restrict_space nOrd mOrd sub function)
  exact seq.znth_eq_of_mem (kpair_mem_restrict_iff.mpr ⟨(nth_in_range mOrd function (sub i inside)).1, inside⟩)

private theorem functions_agree {Y n f g : V} (ord : IsOrdinal n) (left : f ∈ Y ^ n) (right : g ∈ Y ^ n)
    (equal : ∀ i ∈ n, znth f i = znth g i) : f = g := by
  have first := seq_of_function ord left
  have second := seq_of_function ord right
  have sameLength := (first.lh_eq_of (domain_eq_of_mem_function left)).trans
    (second.lh_eq_of (domain_eq_of_mem_function right)).symm
  apply first.lh_ext second sameLength
  intro i x y ax ay
  exact (first.znth_eq_of_mem ax).symm.trans ((equal i (mem_of_mem_functions left ax).1).trans (second.znth_eq_of_mem ay))

/-- Lexicographic order is internally well-founded on sequences of any
internally finite length over an ordinal. -/
theorem finite_lex_well_founded (α : Ordinal V) :
    ∀ n ∈ (ω : V), InternallyWellFounded ((α : V) ^ n) (LexSequence n) := by
  let P (n : V) := InternallyWellFounded ((α : V) ^ n) (LexSequence n)
  have defined : ℒₛₑₜ-predicate[V] P := by
    have lex := lex_sequence_definable (V := V)
    unfold P InternallyWellFounded
    definability
  apply naturalNumber_induction P defined
  · intro S _ nonempty
    obtain ⟨f, inside⟩ := nonempty.nonempty
    refine ⟨f, inside, fun _ _ earlier => ?_⟩
    obtain ⟨i, hi, _⟩ := earlier
    rw [zero_def] at hi
    exact not_mem_empty hi
  · intro n hn previous S subset inhabited
    have nOrd : IsOrdinal n := IsOrdinal.of_mem hn
    letI := nOrd
    have snOrd : IsOrdinal (SetTheory.succ n) := inferInstance
    have subsetSucc : n ⊆ SetTheory.succ n := fun i hi => mem_succ_iff.mpr (.inr hi)
    let prefixes := repl (fun f : V => f ↾ n) (by definability) S
    have prefixSpec (f : V) : f ∈ prefixes ↔ ∃ full ∈ S, f = full ↾ n := repl_spec _
    have prefixSpace : prefixes ⊆ (α : V) ^ n := by
      intro f hf
      obtain ⟨full, inside, rfl⟩ := (prefixSpec f).mp hf
      exact restrict_space nOrd snOrd subsetSucc (subset full inside)
    obtain ⟨start, startIn⟩ := inhabited.nonempty
    obtain ⟨initial, chosen, minimal⟩ := previous prefixes prefixSpace
      ⟨start ↾ n, (prefixSpec _).mpr ⟨start, startIn, rfl⟩⟩
    obtain ⟨full, fullIn, shape⟩ := (prefixSpec initial).mp chosen
    let Good (x : V) := x ∈ (α : V) ∧ ∃ f ∈ S, f ↾ n = initial ∧ znth f n = x
    have goodDef : ℒₛₑₜ-predicate[V] Good := by unfold Good; definability
    have last (f : V) (inS : f ∈ S) : znth f n ∈ (α : V) :=
      (nth_in_range snOrd (subset f inS) (mem_succ_self n)).2
    obtain ⟨x, ⟨_, f, fIn, fPrefix, fLast⟩, firstLast⟩ := exists_minimal Good goodDef
      ⟨(α.ordinal.of_mem (last full fullIn)).toOrdinal, last full fullIn, full, fullIn, shape.symm, rfl⟩
    refine ⟨f, fIn, fun g gIn earlier => ?_⟩
    obtain ⟨i, hi, lower, before⟩ := earlier
    have clipped (g : V) (gIn : g ∈ S) (i : V) (hi : i ∈ n) : znth (g ↾ n) i = znth g i :=
      restrict_nth nOrd snOrd subsetSucc (subset g gIn) hi
    rcases mem_succ_iff.mp hi with lastIndex | inside
    · subst i
      have gPrefix : g ↾ n = initial := by
        rw [← fPrefix]
        apply functions_agree nOrd (restrict_space nOrd snOrd subsetSucc (subset g gIn))
          (restrict_space nOrd snOrd subsetSucc (subset f fIn))
        intro j hj
        rw [clipped g gIn j hj, clipped f fIn j hj]
        exact before j hj
      have earlierValue : znth g n ∈ (x : V) := fLast ▸ lower
      exact not_lt_of_ge (firstLast (α.ordinal.of_mem (last g gIn)).toOrdinal
        ⟨last g gIn, g, gIn, gPrefix, rfl⟩) earlierValue
    · apply minimal (g ↾ n) ((prefixSpec _).mpr ⟨g, gIn, rfl⟩)
      rw [← fPrefix]
      refine ⟨i, inside, ?_, fun j hj => ?_⟩
      · rw [clipped g gIn i inside, clipped f fIn i inside]
        exact lower
      · have inN := nOrd.toIsTransitive.transitive i inside j hj
        rw [clipped g gIn j inN, clipped f fIn j inN]
        exact before j hj

private theorem lex_linear (α : Ordinal V) {n f g : V} (nOrd : IsOrdinal n)
    (left : f ∈ (α : V) ^ n) (right : g ∈ (α : V) ^ n) :
    LexSequence n f g ∨ f = g ∨ LexSequence n g f := by
  by_cases same : f = g
  · exact .inr (.inl same)
  let P (i : V) := i ∈ n ∧ znth f i ≠ znth g i
  have defined : ℒₛₑₜ-predicate[V] P := by unfold P; definability
  have differs : ∃ i : V, P i := by
    by_contra none
    apply same
    apply functions_agree nOrd left right
    intro i hi
    by_contra ne
    exact none ⟨i, hi, ne⟩
  obtain ⟨i, hi, unequal⟩ := differs
  obtain ⟨first, ⟨inside, ne⟩, least⟩ := exists_minimal P defined ⟨(nOrd.of_mem hi).toOrdinal, hi, unequal⟩
  have agrees (j : V) (before : j ∈ (first : V)) : znth f j = znth g j := by
    by_contra diff
    have inN := nOrd.toIsTransitive.transitive _ inside j before
    exact not_lt_of_ge (least (first.ordinal.of_mem before).toOrdinal ⟨inN, diff⟩) before
  have x := α.ordinal.of_mem (nth_in_range nOrd left inside).2
  have y := α.ordinal.of_mem (nth_in_range nOrd right inside).2
  rcases lt_trichotomy x.toOrdinal y.toOrdinal with earlier | eq | later
  · exact .inl ⟨first, inside, earlier, agrees⟩
  · exact (ne (congrArg Ordinal.val eq)).elim
  · exact .inr (.inr ⟨first, inside, later, fun j hj => (agrees j hj).symm⟩)

noncomputable abbrev finiteSequences (Y : V) : V := historySpace (ω : V) Y

private def FiniteSequenceOrder (f g : V) : Prop :=
  lh f ∈ lh g ∨ lh f = lh g ∧ LexSequence (lh f) f g

private def finiteSequenceOrderDef : SetTheorySemisentence 2 :=
  “f g. ∃ m n, !lh.dfn m f ∧ !lh.dfn n g ∧ (m ∈ n ∨ m = n ∧ !lexSequenceDef m f g)”

private theorem finiteSequenceOrder_defines : ℒₛₑₜ-relation[V] FiniteSequenceOrder via finiteSequenceOrderDef :=
  .mk fun v => by simp [finiteSequenceOrderDef, FiniteSequenceOrder, lh.defined.iff, lexSequence_defines.iff,
    Matrix.comp_vecCons', Function.comp_def, Matrix.vec_single_eq_const]

private theorem finiteSequenceOrder_definable : ℒₛₑₜ-relation[V] (FiniteSequenceOrder : V → V → Prop) :=
  finiteSequenceOrder_defines.to_definable

noncomputable def finiteSequenceListing (A : V) : V := canonicalEnumeration A FiniteSequenceOrder finiteSequenceOrder_definable

def finiteSequenceListingDef : SetTheorySemisentence 2 := canonicalEnumerationDef finiteSequenceOrderDef

theorem finiteSequenceListing_defines : ℒₛₑₜ-function₁[V] (finiteSequenceListing : V → V) via finiteSequenceListingDef :=
  canonicalEnumeration_defines finiteSequenceOrder_defines

/-- All internally finite ordinal sequences have an ordinal enumeration
in the model. Order by length first and then by first difference. -/
theorem finiteSequenceListing_spec (α : Ordinal V) :
    ∃ β : Ordinal V, ∃ g ∈ finiteSequences (α : V) ^ (β : V), range g = finiteSequences (α : V) ∧
      finiteSequenceListing (finiteSequences (α : V)) = ⟨(β : V), g⟩ₖ := by
  let W := finiteSequences (α : V)
  have space {f : V} (inside : f ∈ W) : lh f ∈ (ω : V) ∧ f ∈ (α : V) ^ lh f := by
    obtain ⟨n, hn, inSet⟩ := mem_historySpace.mp inside
    have seq := seq_of_function (IsOrdinal.of_mem hn) inSet
    have length := seq.lh_eq_of (domain_eq_of_mem_function inSet)
    exact ⟨length.symm ▸ hn, length.symm ▸ inSet⟩
  apply canonicalEnumeration_spec W FiniteSequenceOrder finiteSequenceOrder_definable
  · intro S sub populated
    obtain ⟨start, inS⟩ := populated.nonempty
    let P (n : V) := n ∈ (ω : V) ∧ ∃ f ∈ S, lh f = n
    have defined : ℒₛₑₜ-predicate[V] P := by unfold P; definability
    obtain ⟨n, ⟨natural, f, inS, length⟩, least⟩ := exists_minimal P defined
      ⟨(isOrdinal_lh start).toOrdinal, (space (sub start inS)).1, start, inS, rfl⟩
    let same := sep S (fun f => lh f = (n : V)) (by definability)
    have read (g : V) : g ∈ same ↔ g ∈ S ∧ lh g = (n : V) := by simp only [same, mem_sep_iff]
    have bounded : same ⊆ (α : V) ^ (n : V) := fun g hg => by
      obtain ⟨inside, exactLength⟩ := (read g).mp hg
      exact exactLength ▸ (space (sub g inside)).2
    obtain ⟨b, chosen, earliest⟩ := finite_lex_well_founded α (n : V) natural same bounded
      ⟨f, (read f).mpr ⟨inS, length⟩⟩
    obtain ⟨bIn, size⟩ := (read b).mp chosen
    refine ⟨b, bIn, fun g inS precedes => ?_⟩
    rcases precedes with shorter | ⟨sameLength, earlier⟩
    · have earlier : (isOrdinal_lh g).toOrdinal < n := by
        change lh g ∈ (n : V)
        change lh g ∈ lh b at shorter
        exact size ▸ shorter
      exact not_lt_of_ge (least (isOrdinal_lh g).toOrdinal ⟨(space (sub g inS)).1, g, inS, rfl⟩) earlier
    · have gn := sameLength.trans size
      exact earliest g ((read g).mpr ⟨inS, gn⟩) (gn ▸ earlier)
  · intro f hf g hg
    rcases lt_trichotomy (isOrdinal_lh f).toOrdinal (isOrdinal_lh g).toOrdinal with smaller | eq | larger
    · exact .inl (.inl smaller)
    · have length : lh f = lh g := congrArg Ordinal.val eq
      rcases lex_linear α (isOrdinal_lh f) (space hf).2 (length.symm ▸ (space hg).2) with before | same | after
      · exact .inl (.inr ⟨length, before⟩)
      · exact .inr (.inl same)
      · exact .inr (.inr (.inr ⟨length.symm, length ▸ after⟩))
    · exact .inr (.inr (.inl larger))

end OpenTuring.SetTheory.Collapse
