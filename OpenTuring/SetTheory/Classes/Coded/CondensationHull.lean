module
public import OpenTuring.SetTheory.Classes.Coded.CondensationQueries
public import OpenTuring.SetTheory.Classes.Coded.SkolemSemantics
public import OpenTuring.SetTheory.Classes.TupleSplit

/-! The small hull used for condensation is constructed by a finite
catalogue of first-order operations and set-satisfaction witness queries. -/
@[expose] public section

namespace OpenTuring.SetTheory.Classes

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.SetTheory.RelativeHierarchy
open OpenTuring.SetTheory.Recursion OpenTuring.SetTheory.Order OpenTuring.SetTheory.Collapse
open OpenTuring.SetTheory.Graphs OpenTuring.OmegaInterpretation

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

structure CondensationHull (hull : V) : Prop where
  naturals : (ω : V) ⊆ hull
  words : formulaRecordTuples V ⊆ hull
  queries : FiniteWitnessClosed CondensationQuery hull

theorem condensation_hull_exists (order : DefinableGlobalWellOrder V) {seed k : V}
    (ordinal : IsOrdinal k) (infinite : (ω : V) ⊆ k) (seedBound : seed ≤# k) :
    ∃ hull, seed ⊆ hull ∧ hull ≤# k ∧ CondensationHull hull := by
  let initial := seed ∪ ((ω : V) ∪ formulaRecordTuples V)
  have initialBound : initial ≤# k := order.binaryUnion_cardLE ordinal infinite seedBound
    (order.binaryUnion_cardLE ordinal infinite (cardLE_of_subset infinite)
      (formulaRecordTuples_cardLE order ordinal infinite))
  obtain ⟨hull, contains, small, closed⟩ := finite_witness_hull_exists order CondensationQuery
    condensationQuery_defined ordinal infinite initialBound
  refine ⟨hull, fun x hx => contains x (mem_union_iff.mpr (.inl hx)), small, ?_⟩
  exact ⟨fun x hx => contains x (mem_union_iff.mpr (.inr (mem_union_iff.mpr (.inl hx)))),
    fun x hx => contains x (mem_union_iff.mpr (.inr (mem_union_iff.mpr (.inr hx)))), closed⟩

namespace CondensationHull

variable {hull : V} (closed : CondensationHull hull)

include closed

theorem empty : (∅ : V) ∈ hull := closed.naturals _ empty_mem_ω

theorem pairing {x y : V} (xIn : x ∈ hull) (yIn : y ∈ hull) : ({x, y} : V) ∈ hull :=
  closed.queries.binary 0 (fun x y : V => {x, y}) (fun _ _ => Iff.rfl) xIn yIn

theorem singleton {x : V} (xIn : x ∈ hull) : ({x} : V) ∈ hull := by
  simpa using closed.pairing xIn xIn

theorem union {x : V} (xIn : x ∈ hull) : ⋃ˢ x ∈ hull :=
  closed.queries.unary 1 (fun x : V => ⋃ˢ x) (fun _ _ => Iff.rfl) xIn

theorem append {x y : V} (xIn : x ∈ hull) (yIn : y ∈ hull) : (x ⁀' y) ∈ hull :=
  closed.queries.binary 2 (fun x y : V => x ⁀' y) (fun _ _ => Iff.rfl) xIn yIn

theorem first {x : V} (xIn : x ∈ hull) : kpair.π₁ x ∈ hull :=
  closed.queries.unary 3 kpair.π₁ (fun _ _ => Iff.rfl) xIn

theorem second {x : V} (xIn : x ∈ hull) : kpair.π₂ x ∈ hull :=
  closed.queries.unary 4 kpair.π₂ (fun _ _ => Iff.rfl) xIn

theorem successor {x : V} (xIn : x ∈ hull) : SetTheory.succ x ∈ hull :=
  closed.queries.unary 5 SetTheory.succ (fun _ _ => Iff.rfl) xIn

theorem stage {a : V} (aIn : a ∈ hull) : relativeConstructibleStage (∅ : V) a ∈ hull :=
  closed.queries.unary 7 (relativeConstructibleStage (∅ : V)) (fun _ _ => Iff.rfl) aIn

theorem lookup {s i : V} (sIn : s ∈ hull) (iIn : i ∈ hull) : znth s i ∈ hull :=
  closed.queries.binary 13 znth (fun _ _ => Iff.rfl) sIn iIn

theorem tuples : tupleUniverse hull ⊆ hull := by
  have tupleDef := (tuple_defines (V := V)).to_definable
  have each : ∀ n ∈ (ω : V), ∀ args, Tuple hull args n → args ∈ hull := by
    apply naturalNumber_induction (fun n => ∀ args, Tuple hull args n → args ∈ hull) (by definability)
    · intro args tuple
      have same := tuple.1.isempty_of_lh_eq_zero (tuple.2.1.trans zero_def)
      exact same.symm ▸ closed.empty
    · intro n natural previous args tuple
      obtain ⟨before, beforeTuple, last, lastIn, rfl⟩ := TupleSplit.split tuple natural
      exact closed.append (previous before beforeTuple) lastIn
  intro args argsIn
  obtain ⟨sequence, finite, entries⟩ := (mem_tupleUniverse _ _).mp argsIn
  exact each (lh args) finite args ⟨sequence, rfl, entries⟩

theorem tuple_trace {d args : V} (inside : args ∈ hull) (tuple : args ∈ tupleUniverse d) :
    args ∈ tupleUniverse (hull ∩ d) := by
  obtain ⟨sequence, finite, entries⟩ := (mem_tupleUniverse d args).mp tuple
  refine (mem_tupleUniverse _ _).mpr ⟨sequence, finite, ?_⟩
  intro x present
  obtain ⟨i, edge⟩ := mem_range_iff.mp present
  have iNat := IsTransitive.ω.transitive _ finite _ (sequence.lt_lh_of_mem edge)
  have located := closed.lookup inside (closed.naturals i iNat)
  rw [sequence.znth_eq_of_mem edge] at located
  exact mem_inter_iff.mpr ⟨located, entries x present⟩

theorem extensional : InternallyExtensional hull (fun a b : V => a ∈ b) := by
  intro x xIn y yIn agree
  by_contra different
  have populated : ∃ z, ¬(z ∈ x ↔ z ∈ y) := by
    by_contra absent
    apply different
    exact mem_ext_iff.mpr (fun z => Classical.not_not.mp (fun failure => absent ⟨z, failure⟩))
  obtain ⟨z, zIn, differs⟩ := closed.queries.request 6 (![x, y] : Fin 2 → V)
    (by intro i; fin_cases i; exact xIn; exact yIn) (fun z => ¬(z ∈ x ↔ z ∈ y))
    (by intro args reads out; change ¬(out ∈ znth args 0 ↔ out ∈ znth args 1) ↔ _
        have first : znth args 0 = x := reads 0
        have second : znth args 1 = y := reads 1
        rw [first, second]) populated
  exact differs (agree z zIn)

theorem collapse_exists :
    ∃ values graph, MostowskiCollapse hull (fun a b : V => a ∈ b) values graph :=
  mostowski_collapse hull (fun a b : V => a ∈ b) (by definability)
    (membership_internallyWellFounded hull) closed.extensional

theorem appearance (constructible : ∀ x : V, RelativeConstructible ∅ x) {x : V} (xIn : x ∈ hull) :
    ∃ a ∈ hull, IsOrdinal a ∧ x ∈ relativeConstructibleStage (∅ : V) a :=
  closed.queries.request 8 (![x] : Fin 1 → V)
    (by intro i; fin_cases i; exact xIn)
    (fun a => IsOrdinal a ∧ x ∈ relativeConstructibleStage (∅ : V) a)
    (by intro args reads out; change (IsOrdinal out ∧ znth args 0 ∈ _) ↔ _
        have first : znth args 0 = x := reads 0
        rw [first]) (constructible x)

theorem appearance_below {x a : V} (xIn : x ∈ hull) (aIn : a ∈ hull)
    (existsLevel : ∃ b ∈ a, x ∈ relativeConstructibleStage (∅ : V) b) :
    ∃ b ∈ hull, b ∈ a ∧ x ∈ relativeConstructibleStage (∅ : V) b :=
  closed.queries.request 9 (![x, a] : Fin 2 → V)
    (by intro i; fin_cases i; exact xIn; exact aIn)
    (fun b => b ∈ a ∧ x ∈ relativeConstructibleStage (∅ : V) b)
    (by intro args reads out; change (out ∈ znth args 1 ∧ znth args 0 ∈ _) ↔ _
        have first : znth args 0 = x := reads 0
        have second : znth args 1 = a := reads 1
        rw [first, second]) existsLevel

theorem truth_witness {d word index args : V}
    (dIn : d ∈ hull) (wordIn : word ∈ hull) (indexIn : index ∈ hull) (argsIn : args ∈ hull)
    (inhabited : ∃ y ∈ d, Satisfies d word index (args ⁀' y)) :
    ∃ y ∈ hull, y ∈ d ∧ Satisfies d word index (args ⁀' y) :=
  closed.queries.request 10 (![d, word, index, args] : Fin 4 → V)
    (by intro i; fin_cases i; exact dIn; exact wordIn; exact indexIn; exact argsIn)
    (fun y => y ∈ d ∧ Satisfies d word index (args ⁀' y))
    (by intro values reads out; change (out ∈ znth values 0 ∧ Satisfies _ _ _ _) ↔ _
        have first : znth values 0 = d := reads 0
        have second : znth values 1 = word := reads 1
        have third : znth values 2 = index := reads 2
        have fourth : znth values 3 = args := reads 3
        rw [first, second, third, fourth]) inhabited

theorem descriptor {d subset : V} (dIn : d ∈ hull) (subsetIn : subset ∈ hull)
    (defined : subset ∈ definableSubsets d) :
    ∃ descriptor ∈ hull, DefinitionDescriptor d subset descriptor :=
  closed.queries.request 11 (![d, subset] : Fin 2 → V)
    (by intro i; fin_cases i; exact dIn; exact subsetIn)
    (DefinitionDescriptor d subset)
    (by intro args reads out; change DefinitionDescriptor (znth args 0) (znth args 1) out ↔ _
        have first : znth args 0 = d := reads 0
        have second : znth args 1 = subset := reads 1
        rw [first, second]) (definitionDescriptor_exists defined)

theorem definable_subset {d word index args : V}
    (dIn : d ∈ hull) (wordIn : word ∈ hull) (indexIn : index ∈ hull) (argsIn : args ∈ hull) :
    ∃ subset ∈ hull, SatisfactionSubset d word index args subset :=
  closed.queries.request 12 (![d, word, index, args] : Fin 4 → V)
    (by intro i; fin_cases i; exact dIn; exact wordIn; exact indexIn; exact argsIn)
    (SatisfactionSubset d word index args)
    (by intro values reads out; change SatisfactionSubset (znth values 0) (znth values 1)
          (znth values 2) (znth values 3) out ↔ _
        have first : znth values 0 = d := reads 0
        have second : znth values 1 = word := reads 1
        have third : znth values 2 = index := reads 2
        have fourth : znth values 3 = args := reads 3
        rw [first, second, third, fourth]) (satisfactionSubset_exists d word index args)

theorem trace_skolem {d : V} (dIn : d ∈ hull) : SkolemClosed d (hull ∩ d) := by
  intro word formed index indexIn args argsIn inhabited
  obtain ⟨clean, cleanIn, _, _, _, _, agrees⟩ := normalize_formula_word formed
  have indexNat : index ∈ (ω : V) := IsTransitive.ω.transitive _ formed.2.1 _ indexIn
  have tupleIn : args ∈ tupleUniverse hull := tupleUniverse_mono
    (fun x hx => (mem_inter_iff.mp hx).1) args argsIn
  have cleanWitness : ∃ y ∈ d, Satisfies d clean index (args ⁀' y) :=
    inhabited.imp fun y answer => ⟨answer.1, (agrees d index _).mpr answer.2⟩
  obtain ⟨y, yIn, yD, holds⟩ := closed.truth_witness dIn (closed.words clean cleanIn)
    (closed.naturals index indexNat) (closed.tuples args tupleIn) cleanWitness
  exact ⟨y, mem_inter_iff.mpr ⟨yIn, yD⟩, (agrees d index _).mp holds⟩

theorem trace_elementary {d : V} (dIn : d ∈ hull) : ElementarySubset d (hull ∩ d) :=
  (closed.trace_skolem dIn).elementary (fun x hx => (mem_inter_iff.mp hx).2)

end CondensationHull
end OpenTuring.SetTheory.Classes
