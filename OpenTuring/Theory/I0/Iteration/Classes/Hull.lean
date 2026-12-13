module
public import OpenTuring.SetTheory.Recursion.FoundationIteration
public import OpenTuring.Theory.I0.Iteration.Ultrapower.CarrierTheta
public import OpenTuring.SetTheory.Classes.TransitiveClassRanks
public import OpenTuring.SetTheory.Classes.Coded.TupleSemantics
public import OpenTuring.SetTheory.Classes.Coded.HullWitnesses
public import OpenTuring.SetTheory.Classes.RelativeConstructibleModel
public import OpenTuring.SetTheory.Classes.Coded.SmallStageCovers

public section

open OpenTuring.SetTheory.Classes (RelativeConstructible class_mem relativeConstructibleStage stage_in_class stage_zero_of_transitive stages_transitive)

open OpenTuring.SetTheory.Recursion

open OpenTuring.OmegaInterpretation OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Classes (TransitiveClass)
open OpenTuring.SetTheory.Graphs

open OpenTuring.SetTheory.Classes (ConstructiblePoint basePoint class_zf)

namespace OpenTuring.SetTheory.RelativeHierarchy

open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Coding.FormulaWords
open OpenTuring.SetTheory.Coding.AssignmentCode (Domain)
open OpenTuring.FirstOrder.MembershipFragment (Formula)
open OpenTuring.SetTheory.Coding.SetElementarity (domainMem)
open OpenTuring.SetTheory.Rank (cumulativeLevel cumulativeLevel_mono)
open OpenTuring.SetTheory.Graphs (functionGraphOver functionGraphOver_apply functionGraphOver_function)
open OpenTuring.SetTheory.Choice (compose_onto)
open OpenTuring.SetTheory.Collapse (InternallyExtensional InternallyWellFounded MostowskiCollapse mostowski_collapse)

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private theorem chart_ranges_increase (r : V → V) (defined : ℒₛₑₜ-function₁[V] r)
    (steps : ∀ n ∈ (ω : V), range (r n) ⊆ range (r (SetTheory.succ n))) :
    ∀ n ∈ (ω : V), ∀ m ∈ (ω : V), m ⊆ n → range (r m) ⊆ range (r n) := by
  let P (n : V) := ∀ m ∈ (ω : V), m ⊆ n → range (r m) ⊆ range (r n)
  have defP : ℒₛₑₜ-predicate[V] P := by
    letI := defined
    unfold P
    definability
  apply naturalNumber_induction P defP
  · intro a _ included
    have same : a = (0 : V) := subset_antisymm included (by simp [zero_def])
    simpa only [same] using subset_refl (range (r (0 : V)))
  · intro n hn earlier m hm le
    let k := (IsOrdinal.nat hm).toOrdinal
    let j := (IsOrdinal.nat hn).toOrdinal
    rcases eq_or_lt_of_le (show k ≤ j.succ from le) with equal | less
    · have same : m = SetTheory.succ n := congrArg Ordinal.val equal
      simpa only [same] using subset_refl (range (r (SetTheory.succ n)))
    · have inside : m ∈ SetTheory.succ n := less
      have before : m ⊆ n := by
        rcases mem_succ_iff.mp inside with rfl | h
        · exact subset_refl _
        · exact (IsOrdinal.nat hn).toIsTransitive.transitive m h
      exact subset_trans (earlier m hm before) (steps n hn)

/-- An internally finite tuple in a countable increasing union already
belongs to one member of the union. -/
private theorem tuple_bounded_in_union (r : V → V) (rDef : ℒₛₑₜ-function₁[V] r) (H : V)
    (covers : ∀ x ∈ H, ∃ i ∈ (ω : V), x ∈ range (r i))
    (monotone : ∀ n ∈ (ω : V), ∀ m ∈ (ω : V), m ⊆ n → range (r m) ⊆ range (r n))
    {args : V} (tuple : args ∈ tupleUniverse H) :
    ∃ n ∈ (ω : V), args ∈ tupleUniverse (range (r n)) := by
  let P (n : V) := ∀ q : V, Seq q → lh q = n → range q ⊆ H →
    ∃ k ∈ (ω : V), range q ⊆ range (r k)
  have defP : ℒₛₑₜ-predicate[V] P := by
    letI := rDef
    unfold P
    definability
  have every : ∀ n ∈ (ω : V), P n := by
    apply naturalNumber_induction P defP
    · intro q seq length _
      refine ⟨0, zero_mem_ω, fun y inRange => ?_⟩
      obtain ⟨i, entry⟩ := mem_range_iff.mp inRange
      have inside := seq.lt_lh_of_mem entry
      rw [length, zero_def] at inside
      exact (not_mem_empty inside).elim
    · intro n hn prior q seq length values
      have ord := IsOrdinal.nat hn
      have shorter : n ⊆ lh q := by
        rw [length]
        exact fun i hi => mem_succ_iff.mpr (.inr hi)
      have previous := seq.restrict shorter
      have previousValues : range (q ↾ n) ⊆ H := by
        intro y hit
        obtain ⟨i, entry⟩ := mem_range_iff.mp hit
        exact values y (mem_range_of_kpair_mem (kpair_mem_restrict_iff.mp entry).1)
      obtain ⟨i, hi, earlier⟩ := prior (q ↾ n) previous (seq.lh_restrict shorter) previousValues
      have nIn : n ∈ lh q := length.symm ▸ mem_succ_self n
      obtain ⟨j, hj, last⟩ := covers (znth q n) (values _ (mem_range_of_kpair_mem (seq.znth nIn)))
      let a := (IsOrdinal.nat hi).toOrdinal
      let b := (IsOrdinal.nat hj).toOrdinal
      let bound := max a b
      have natBound : bound.val ∈ (ω : V) := by
        rcases le_total a b with le | le
        · have h : b.val ∈ (ω : V) := hj
          simpa only [bound, max_eq_right le] using h
        · have h : a.val ∈ (ω : V) := hi
          simpa only [bound, max_eq_left le] using h
      refine ⟨bound.val, natBound, fun y hit => ?_⟩
      obtain ⟨k, edge⟩ := mem_range_iff.mp hit
      have atK : k ∈ SetTheory.succ n := length ▸ seq.lt_lh_of_mem edge
      rcases mem_succ_iff.mp atK with rfl | older
      · have same := seq.znth_eq_of_mem edge
        exact same ▸ (monotone bound.val natBound j hj (le_max_right a b) _ last)
      · have inPrefix : y ∈ range (q ↾ n) :=
          mem_range_of_kpair_mem (kpair_mem_restrict_iff.mpr ⟨edge, older⟩)
        exact monotone bound.val natBound i hi (le_max_left a b) y (earlier y inPrefix)
  obtain ⟨seq, finite, values⟩ := (mem_tupleUniverse H args).mp tuple
  obtain ⟨n, hn, all⟩ := every (lh args) finite args seq rfl values
  exact ⟨n, hn, (mem_tupleUniverse _ _).mpr ⟨seq, finite, all⟩⟩

/-- A single constructible carrier chart covers a hull closed under
witnesses to internally finite formulas in the ambient set structure. -/
theorem carrier_coded_hull {C S square head indices initial sentinel other chart : V}
    (θ : Ordinal V) (positive : (∅ : V) ∈ (θ : V))
    (sourceFn : chart ∈ S ^ (C ×ˢ (θ : V))) (sourceOnto : range chart = S)
    (sentinelIn : sentinel ∈ C) (otherIn : other ∈ C) (distinct : other ≠ sentinel)
    (squareFn : square ∈ (C ×ˢ C) ^ C) (squareOnto : range square = C ×ˢ C)
    (headFn : head ∈ (C ×ˢ ((ω : V) ×ˢ tupleUniverse C)) ^ C)
    (headOnto : range head = C ×ˢ ((ω : V) ×ˢ tupleUniverse C))
    (indexFn : indices ∈ (ω : V) ^ C) (indexOnto : range indices = (ω : V))
    (initialFn : initial ∈ S ^ C) :
    ∃ H p, H ⊆ S ∧ range initial ⊆ H ∧ p ∈ H ^ C ∧ range p = H ∧
      ∀ w ∈ C, ∀ i ∈ (ω : V), ∀ args ∈ tupleUniverse H,
        (∃ y ∈ S, Satisfies S w i (args ⁀' y)) →
        ∃ y ∈ H, Satisfies S w i (args ⁀' y) := by
  obtain ⟨witnesses, witnessFn, enough⟩ := hull_witness_graph θ positive sourceFn sourceOnto
  let f := hullStep C square head witnesses sentinel
  obtain ⟨r, defR, start, successor⟩ :=
    OpenTuring.SetTheory.Recursion.definable_iteration initial f (hullStep_definable C square head witnesses sentinel)
  have each : ∀ n ∈ (ω : V), r n ∈ S ^ C := by
    let P (n : V) := r n ∈ S ^ C
    have defP : ℒₛₑₜ-predicate[V] P := by
      letI := defR
      unfold P
      definability
    apply naturalNumber_induction P defP
    · change r 0 ∈ S ^ C
      rwa [start]
    · intro n hn old
      change r (SetTheory.succ n) ∈ S ^ C
      rw [successor n hn]
      exact (hullStep_covers sentinelIn otherIn distinct squareFn squareOnto headFn headOnto witnessFn old).1
  have grows : ∀ n ∈ (ω : V), range (r n) ⊆ range (r (SetTheory.succ n)) := by
    intro n hn
    rw [successor n hn]
    exact (hullStep_covers sentinelIn otherIn distinct squareFn squareOnto headFn headOnto witnessFn (each n hn)).2.1
  let prior := functionGraphOver (ω : V) r defR
  have priorFn : prior ∈ (S ^ C) ^ (ω : V) :=
    functionGraphOver_function _ _ r defR each
  have seq : Seq prior := ⟨IsFunction.of_mem priorFn, ω, domain_eq_of_mem_function priorFn, inferInstance⟩
  have len : lh prior = (ω : V) := seq.lh_eq_of (domain_eq_of_mem_function priorFn)
  have priorReads (i : V) (hi : i ∈ (ω : V)) : znth prior i = r i :=
    seq.znth_eq_of_mem ((functionGraphOver_apply _ r defR i _).mpr ⟨hi, rfl⟩)
  let rangeAt (n : V) := range (r n)
  have defRange : ℒₛₑₜ-function₁[V] rangeAt := by
    letI := defR
    unfold rangeAt
    definability
  let levels := functionGraphOver (ω : V) rangeAt defRange
  let H := ⋃ˢ range levels
  have joined (y : V) : y ∈ H ↔ ∃ n ∈ (ω : V), y ∈ range (r n) := by
    change y ∈ ⋃ˢ range levels ↔ _
    rw [mem_sUnion_iff]
    constructor
    · rintro ⟨level, has, inLevel⟩
      obtain ⟨i, slot⟩ := mem_range_iff.mp has
      obtain ⟨hi, rfl⟩ := (functionGraphOver_apply _ rangeAt defRange i level).mp slot
      exact ⟨i, hi, inLevel⟩
    · rintro ⟨i, hi, inside⟩
      exact ⟨rangeAt i, mem_range_of_kpair_mem ((functionGraphOver_apply _ rangeAt defRange i _).mpr ⟨hi, rfl⟩), inside⟩
  obtain ⟨fn, onto⟩ := limitChart_spec (Ordinal.ω (V := V)) (Ordinal.ω (V := V)) le_rfl empty_mem_ω
    squareFn squareOnto indexFn indexOnto len rangeAt (fun n hn => by
      rw [priorReads n hn]
      exact ⟨mem_function_range_of_mem_function (each n hn), rfl⟩) H joined
  refine ⟨H, limitChart C square indices prior, ?_, ?_, fn, onto, ?_⟩
  · intro y hy
    obtain ⟨n, hn, inStage⟩ := (joined y).mp hy
    obtain ⟨x, entry⟩ := mem_range_iff.mp inStage
    exact (mem_of_mem_functions (each n hn) entry).2
  · exact fun y hy => (joined y).mpr ⟨0, zero_mem_ω, start.symm ▸ hy⟩
  · intro w hw i hi args tuple existsY
    obtain ⟨n, hn, belongs⟩ := tuple_bounded_in_union r defR H
      (fun y hy => (joined y).mp hy) (chart_ranges_increase r defR grows) tuple
    obtain ⟨names, named, t, ht, y, _, entry, valid⟩ := enough (r n) (each n hn) w hw i hi args belongs existsY
    have label : (⟨w, i, names⟩ₖ : V) ∈ C ×ˢ ((ω : V) ×ˢ tupleUniverse C) :=
      mem_prod_iff.mpr ⟨w, hw, _, mem_prod_iff.mpr ⟨i, hi, names, named, rfl⟩, rfl⟩
    have inside := (hullStep_covers sentinelIn otherIn distinct squareFn squareOnto headFn headOnto witnessFn
      (each n hn)).2.2 _ label t ht y entry
    exact ⟨y, (joined y).mpr ⟨_, ω_succ_closed hn, (successor n hn).symm ▸ inside⟩, valid⟩

local notation "E" => (fun (a b : V) => a ∈ b)

/-- The coded witness property implies elementary inclusion for each
formula. The parameter tuple supplied to the witness graph remains a
tuple in the hull throughout the translation. -/
theorem hull_inclusion_elementary {C S H : V} (γ : Ordinal V) (closed : OpenTuring.SetTheory.Rank.SuccClosed γ)
    (naturals : (ω : V) ⊆ cumulativeLevel (γ : V)) (carrier : C = cumulativeLevel (γ.succ : V))
    (included : H ⊆ S)
    (witnesses : ∀ w ∈ C, ∀ i ∈ (ω : V), ∀ args ∈ tupleUniverse H,
      (∃ y ∈ S, Satisfies S w i (args ⁀' y)) → ∃ y ∈ H, Satisfies S w i (args ⁀' y)) :
    let lift (x : Domain E H) : Domain E S := ⟨x.val, included _ x.property⟩
    ∀ {n : Nat} (φ : Formula n) (v : Fin n → Domain E H),
      φ.eval (domainMem H) v ↔ φ.eval (domainMem S) (lift ∘ v) := by
  let lift (x : Domain E H) : Domain E S := ⟨x.val, included _ x.property⟩
  have extend {n : Nat} (body : Formula (n + 1)) (v : Fin n → Domain E H)
      (h : ∃ x : Domain E S, body.eval (domainMem S) (Fin.cases x (lift ∘ v))) :
      ∃ x : Domain E H, body.eval (domainMem S) (Fin.cases (lift x) (lift ∘ v)) := by
    have empty : IsFormulaWord (∅ : V) := by simp [IsFormulaWord]
    obtain ⟨original, i, code⟩ := encode_finite_formula body ∅ empty
    obtain ⟨w, hw, _, _, _, _, semantics⟩ := formula_word_in_carrier γ closed naturals code.formed
    have iNat : i ∈ (ω : V) :=
      (show IsOrdinal (ω : V) from inferInstance).toIsTransitive.transitive _ code.formed.2.1 i code.indexMem
    obtain ⟨args, matching⟩ := matching_arguments_exist v
    have covered : args ∈ tupleUniverse H :=
      (mem_tupleUniverse _ _).mpr ⟨matching.tuple.1,
        matching.tuple.2.1.symm ▸ ofNat_mem_ω n, matching.tuple.2.2⟩
    have lifted : MatchesArguments args (lift ∘ v) :=
      ⟨⟨matching.tuple.1, matching.tuple.2.1, subset_trans matching.tuple.2.2 included⟩, matching.reads⟩
    have actual (x : Domain E S) :
        Satisfies S w i (args ⁀' x.val) ↔ body.eval (domainMem S) (Fin.cases x (lift ∘ v)) :=
      (semantics S i (args ⁀' x.val)).trans (code.evaluates (lifted.append x))
    obtain ⟨x, hx⟩ := h
    obtain ⟨y, hy, sat⟩ := witnesses w (carrier.symm ▸ hw) i iNat args covered
      ⟨x.val, x.property, (actual x).mpr hx⟩
    exact ⟨⟨y, hy⟩, (actual (lift ⟨y, hy⟩)).mp sat⟩
  have lift_cons {n : Nat} (x : Domain E H) (v : Fin n → Domain E H) :
      lift ∘ Fin.cases x v = Fin.cases (lift x) (lift ∘ v) := by
    funext i
    cases i using Fin.cases <;> rfl
  dsimp only
  intro n φ
  induction φ with
  | mem i j => intro v; rfl
  | eq i j =>
    intro v
    change v i = v j ↔ lift (v i) = lift (v j)
    exact ⟨congrArg lift, fun h => Subtype.ext (congrArg (fun p : Domain E S => p.val) h)⟩
  | bot => intro v; rfl
  | imp p q hp hq => intro v; exact (hp v).imp (hq v)
  | ex body ih =>
    intro v
    change (∃ x : Domain E H, body.eval (domainMem H) (Fin.cases x v)) ↔
      ∃ x : Domain E S, body.eval (domainMem S) (Fin.cases x (lift ∘ v))
    constructor
    · rintro ⟨x, hx⟩
      exact ⟨lift x, lift_cons x v ▸ (ih (Fin.cases x v)).mp hx⟩
    · intro h
      obtain ⟨x, hx⟩ := extend body v h
      exact ⟨x, (ih (Fin.cases x v)).mpr ((lift_cons x v).symm ▸ hx)⟩

/-- Construct the hull inside the relative constructible model, with
the carrier and a given parameter included from the first chart. -/
theorem constructible_carrier_hull {X A : V} (γ β : Ordinal V) (closed : OpenTuring.SetTheory.Rank.SuccClosed γ)
    (naturals : (ω : V) ⊆ cumulativeLevel (γ : V)) (carrier : X = cumulativeLevel (γ.succ : V))
    (baseIn : X ∈ relativeConstructibleStage X β.val) (paramIn : A ∈ relativeConstructibleStage X β.val) :
    letI := class_zf X
    let C := basePoint X
    let S : ConstructiblePoint X := ⟨relativeConstructibleStage X β.val, stage_in_class X β⟩
    ∃ H p : ConstructiblePoint X, H ⊆ S ∧ C ⊆ H ∧ C ∈ H ∧ A ∈ H.val ∧ p ∈ H ^ C ∧ range p = H ∧
      ∀ w ∈ C, ∀ i ∈ (ω : ConstructiblePoint X), ∀ args ∈ tupleUniverse H,
        (∃ y ∈ S, Satisfies S w i (args ⁀' y)) → ∃ y ∈ H, Satisfies S w i (args ⁀' y) := by
  letI := class_zf X
  let Point := ConstructiblePoint X
  let C := basePoint X
  let S : Point := ⟨relativeConstructibleStage X β.val, stage_in_class X β⟩
  let a : Point := ⟨A, class_mem S.property paramIn⟩
  obtain ⟨θ, chart, chartFn, chartOnto⟩ := all_stages_enumerable γ closed naturals carrier β
  have positive : (∅ : Point) ∈ (θ : Point) := by
    have inRange : C ∈ range chart := by rw [chartOnto]; exact baseIn
    obtain ⟨p, hit⟩ := mem_range_iff.mp inRange
    obtain ⟨_, _, i, hi, _⟩ := mem_prod_iff.mp (mem_of_mem_functions chartFn hit).1
    exact lt_of_le_of_lt (bot_le : (⊥ : Ordinal Point) ≤ (IsOrdinal.of_mem hi).toOrdinal)
      (show (IsOrdinal.of_mem hi).toOrdinal < θ from hi)
  have naturalIn : (ω : Point) ⊆ C := by
    intro n hn
    have small : n.val ∈ (ω : V) := by
      have localMem : n.val ∈ (ω : Point).val := hn
      rwa [(TransitiveClass.omega_val TransitiveClass.ContainsOmega.omega_mem)] at localMem
    have inRank : n.val ∈ cumulativeLevel (γ.succ : V) :=
      cumulativeLevel_mono (le_of_lt γ.lt_succ) n.val (naturals n.val small)
    change n.val ∈ X
    exact Eq.mpr (congrArg (fun Z : V => n.val ∈ Z) carrier) inRank
  have zero : (0 : Point) ∈ C := naturalIn _ zero_mem_ω
  have one : (1 : Point) ∈ C := naturalIn _ (ofNat_mem_ω 1)
  obtain ⟨indices, indexFn, indexOnto⟩ := OpenTuring.SetTheory.Choice.subset_retraction naturalIn (show IsNonempty (ω : Point) from inferInstance)
  obtain ⟨square, squareFn, squareOnto⟩ := RankStage.class_carrier_square C γ closed naturals carrier
  have rankIn : RelativeConstructible X (cumulativeLevel (γ.succ : V)) := carrier ▸ C.property
  obtain ⟨tuples, tupleFn, tupleOnto⟩ := carrier_enumerates_finite_sequences γ closed naturals rankIn
  have same : (⟨cumulativeLevel (γ.succ : V), rankIn⟩ : Point) = C := Subtype.ext carrier.symm
  obtain ⟨head, headFn, headOnto⟩ := head_chart_from_pairs zero naturalIn squareFn squareOnto
    (same ▸ tupleFn) (same ▸ tupleOnto)
  have ambientTrans : IsTransitive X := carrier.symm ▸ OpenTuring.SetTheory.Rank.level_transitive γ.succ
  have cTrans : IsTransitive C := (TransitiveClass.transitive_iff C).mpr ambientTrans
  have sTrans : IsTransitive S := (TransitiveClass.transitive_iff S).mpr (stages_transitive X β)
  obtain ⟨base, baseFn, baseOnto⟩ := initial_chart_from_pairs cTrans zero one SetTheory.one_ne_zero squareFn squareOnto
  rw [stage_zero_of_transitive cTrans] at baseFn baseOnto
  obtain ⟨initial, initialFn, initialOnto⟩ := carrier_chart_insert (added := a)
    zero one SetTheory.one_ne_zero squareFn squareOnto baseFn baseOnto
  have Csub := sTrans.transitive C (show C ∈ S from baseIn)
  have fits : insert a (insert C C) ⊆ S := by
    intro y hy
    rcases mem_insert.mp hy with rfl | hy
    · exact paramIn
    · rcases mem_insert.mp hy with rfl | hy
      · exact baseIn
      · exact Csub y hy
  obtain ⟨H, p, sub, includes, fn, onto, witnessed⟩ := carrier_coded_hull θ positive chartFn chartOnto zero one
    SetTheory.one_ne_zero squareFn squareOnto headFn headOnto indexFn indexOnto
    (mem_function_of_mem_function_of_subset initialFn fits)
  rw [initialOnto] at includes
  exact ⟨H, p, sub, fun y hy => includes y (mem_insert.mpr (.inr (mem_insert.mpr (.inr hy)))),
    includes C (mem_insert.mpr (.inr (mem_insert.mpr (.inl rfl)))),
    includes a (mem_insert.mpr (.inl rfl)), fn, onto, witnessed⟩

private def distinguishingFormula : Formula 2 :=
  .ex ((.mem 0 1 : Formula 3).conjunction ((.mem 0 2 : Formula 3).negation))

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
private theorem distinguishing_eval {D : V} (a b : Domain E D) :
    distinguishingFormula.eval (domainMem D) ![a, b] ↔ ∃ x ∈ D, x ∈ a.val ∧ x ∉ b.val := by
  change (∃ x : Domain E D, ((.mem 0 1 : Formula 3).conjunction ((.mem 0 2 : Formula 3).negation)).eval
    (domainMem D) (Fin.cases x ![a, b])) ↔ _
  have read (x : Domain E D) : ((.mem 0 1 : Formula 3).conjunction ((.mem 0 2 : Formula 3).negation)).eval
      (domainMem D) (Fin.cases x ![a, b]) ↔ x.val ∈ a.val ∧ x.val ∉ b.val := by
    rw [Formula.eval_conjunction, Formula.eval_negation]
    rfl
  exact ⟨fun ⟨x, h⟩ => ⟨x.val, x.property, (read x).mp h⟩, fun ⟨x, hx, h⟩ => ⟨⟨x, hx⟩, (read _).mpr h⟩⟩

private theorem elementary_hull_extensional {H S : V} (sub : H ⊆ S) (transitive : IsTransitive S)
    (elementary : let lift (x : Domain E H) : Domain E S := ⟨x.val, sub _ x.property⟩
      ∀ {n : Nat} (φ : Formula n) (v : Fin n → Domain E H),
        φ.eval (domainMem H) v ↔ φ.eval (domainMem S) (lift ∘ v)) :
    InternallyExtensional H E := by
  let lift (x : Domain E H) : Domain E S := ⟨x.val, sub _ x.property⟩
  have transfer (a b : Domain E H) (agrees : ∀ x ∈ H, x ∈ a.val → x ∈ b.val) : a.val ⊆ b.val := by
    intro x inA
    by_contra outside
    have inS := transitive.transitive a.val (sub _ a.property) x inA
    have separates := (distinguishing_eval (lift a) (lift b)).mpr ⟨x, inS, inA, outside⟩
    have mapEnv : lift ∘ (![a, b] : Fin 2 → Domain E H) = ![lift a, lift b] := by
      funext i
      fin_cases i <;> rfl
    have reflection := elementary distinguishingFormula ![a, b]
    change distinguishingFormula.eval (domainMem H) ![a, b] ↔
      distinguishingFormula.eval (domainMem S) (lift ∘ ![a, b]) at reflection
    rw [mapEnv] at reflection
    obtain ⟨y, hy, fromA, missing⟩ := (distinguishing_eval a b).mp (reflection.mpr separates)
    exact missing (agrees y hy fromA)
  intro x hx y hy same
  exact subset_antisymm (transfer ⟨x, hx⟩ ⟨y, hy⟩ fun z hz => (same z hz).mp)
    (transfer ⟨y, hy⟩ ⟨x, hx⟩ fun z hz => (same z hz).mpr)

/-- Collapse the hull inside the model. The collapsed set keeps a
carrier chart, while the equivalence transports each formula. -/
theorem collapse_elementary_hull {C H S p : V} (sub : H ⊆ S) (transitive : IsTransitive S)
    (chart : p ∈ H ^ C) (onto : range p = H)
    (elementary : let lift (x : Domain E H) : Domain E S := ⟨x.val, sub _ x.property⟩
      ∀ {n : Nat} (φ : Formula n) (v : Fin n → Domain E H),
        φ.eval (domainMem H) v ↔ φ.eval (domainMem S) (lift ∘ v)) :
    ∃ T g, MostowskiCollapse H E T g ∧ compose p g ∈ T ^ C ∧ range (compose p g) = T ∧
      ∃ e : Domain E H ≃ Domain E T, (∀ x, (⟨x.val, (e x).val⟩ₖ : V) ∈ g) ∧
        let lift (x : Domain E H) : Domain E S := ⟨x.val, sub _ x.property⟩
        ∀ {n : Nat} (φ : Formula n) (v : Fin n → Domain E H),
          φ.eval (domainMem S) (lift ∘ v) ↔ φ.eval (domainMem T) (e ∘ v) := by
  have wf : InternallyWellFounded H E := by
    intro B _ inhabited
    letI := inhabited
    exact SetTheory.foundation B
  obtain ⟨T, g, collapse⟩ := mostowski_collapse H E (by definability) wf
    (elementary_hull_extensional sub transitive elementary)
  have found (a : Domain E H) : ∃ y ∈ T, (⟨a.val, y⟩ₖ : V) ∈ g :=
    exists_of_mem_function collapse.function a.val a.property
  let f (a : Domain E H) : Domain E T := ⟨Classical.choose (found a), (Classical.choose_spec (found a)).1⟩
  have reads (a : Domain E H) : (⟨a.val, (f a).val⟩ₖ : V) ∈ g := (Classical.choose_spec (found a)).2
  have injective : Function.Injective f := by
    intro a b same
    exact Subtype.ext ((collapse.reflects _ _ _ _ (reads a) (reads b)).1.mpr (congrArg Subtype.val same))
  have surjective : Function.Surjective f := by
    intro b
    have inRange : b.val ∈ range g := by rw [collapse.onto]; exact b.property
    obtain ⟨a, edge⟩ := mem_range_iff.mp inRange
    let x : Domain E H := ⟨a, (mem_of_mem_functions collapse.function edge).1⟩
    letI := IsFunction.of_mem collapse.function
    exact ⟨x, Subtype.ext (IsFunction.unique (reads x) edge)⟩
  let e := Equiv.ofBijective f ⟨injective, surjective⟩
  have respects (a b : Domain E H) : domainMem H a b ↔ domainMem T (e a) (e b) :=
    (collapse.reflects _ _ _ _ (reads a) (reads b)).2
  exact ⟨T, g, collapse, compose_function chart collapse.function, compose_onto collapse.function onto collapse.onto,
    e, reads, fun φ v => (elementary φ v).symm.trans (Formula.eval_equiv e _ _ respects φ v)⟩

/-- Collapse a constructible hull containing the carrier and a subset
of it. Both parameters are fixed, and its ordinals are bounded by Θ. -/
theorem constructible_hull_collapse {X A : V} (γ β : Ordinal V) (closed : OpenTuring.SetTheory.Rank.SuccClosed γ)
    (naturals : (ω : V) ⊆ cumulativeLevel (γ : V)) (carrier : X = cumulativeLevel (γ.succ : V))
    (subset : A ⊆ X) (baseIn : X ∈ relativeConstructibleStage X β.val)
    (paramIn : A ∈ relativeConstructibleStage X β.val) :
    letI := class_zf X
    let Point := ConstructiblePoint X
    let R (x y : Point) := x ∈ y
    let C := basePoint X
    let S : Point := ⟨relativeConstructibleStage X β.val, stage_in_class X β⟩
    let a : Point := ⟨A, class_mem S.property paramIn⟩
    ∀ θ : Point, OpenTuring.Theory.I0.Iteration.CarrierTheta C θ →
      ∃ (T : Point) (cIn : C ∈ T) (aIn : a ∈ T), IsTransitive T ∧
        (∀ α : Ordinal Point, α.val ∈ T → α.val ∈ θ) ∧
        ∀ φ : Formula 2, φ.eval (domainMem S) (![⟨C, baseIn⟩, ⟨a, paramIn⟩] : Fin 2 → Domain R S) ↔
          φ.eval (domainMem T) (![⟨C, cIn⟩, ⟨a, aIn⟩] : Fin 2 → Domain R T) := by
  letI := class_zf X
  let Point := ConstructiblePoint X
  let R (x y : Point) := x ∈ y
  let C := basePoint X
  let S : Point := ⟨relativeConstructibleStage X β.val, stage_in_class X β⟩
  let a : Point := ⟨A, class_mem S.property paramIn⟩
  let liftOrd (δ : Ordinal V) : Point := ⟨δ, OpenTuring.SetTheory.Classes.ordinal_in_class X δ⟩
  let Γ := ((TransitiveClass.ordinal_iff (liftOrd γ)).mpr γ.ordinal).toOrdinal
  have succName : Γ.succ.val = liftOrd γ.succ := Subtype.ext (TransitiveClass.succ_val (liftOrd γ))
  have classClosed : OpenTuring.SetTheory.Rank.SuccClosed Γ := by
    intro i below
    let actual := ((TransitiveClass.ordinal_iff i.val).mp i.ordinal).toOrdinal
    have moved := closed actual (show actual < γ from below)
    change (SetTheory.succ i.val).val ∈ γ.val
    rw [TransitiveClass.succ_val]
    exact moved
  have rankIn : RelativeConstructible X (cumulativeLevel (γ.succ : V)) := carrier ▸ C.property
  have localLevel (δ : Ordinal V) (below : δ ≤ γ.succ) :
      (cumulativeLevel (liftOrd δ)).val = cumulativeLevel (δ : V) :=
    TransitiveClass.cumulativeLevel_val γ.succ rankIn (OpenTuring.SetTheory.Classes.ordinal_in_class X) δ below
  have classCarrier : C = cumulativeLevel (Γ.succ : Point) := by
    apply Subtype.ext
    rw [succName]
    exact carrier.trans (localLevel γ.succ le_rfl).symm
  have classNaturals : (ω : Point) ⊆ cumulativeLevel (Γ : Point) := by
    intro n hn
    change n.val ∈ (cumulativeLevel (liftOrd γ)).val
    rw [localLevel γ (le_of_lt γ.lt_succ)]
    exact naturals _ ((TransitiveClass.omega_val (P := RelativeConstructible X) TransitiveClass.ContainsOmega.omega_mem) ▸ (show n.val ∈ (ω : Point).val from hn))
  dsimp only
  intro θ least
  obtain ⟨H, p, sub, cSub, cH, aH, fn, onto, witnesses⟩ :=
    constructible_carrier_hull (X := X) (A := A) γ β closed naturals carrier baseIn paramIn
  have transitive : IsTransitive S := (TransitiveClass.transitive_iff S).mpr (stages_transitive X β)
  obtain ⟨T, g, collapse, collapsedChart, collapsedOnto, e, reads, truth⟩ :=
    collapse_elementary_hull sub transitive fn onto
      (fun φ v => hull_inclusion_elementary Γ classClosed classNaturals classCarrier sub witnesses φ v)
  let base : Point := insert a (insert C C)
  have ambientTrans : IsTransitive X := carrier.symm ▸ OpenTuring.SetTheory.Rank.level_transitive γ.succ
  have cTrans : IsTransitive C := (TransitiveClass.transitive_iff C).mpr ambientTrans
  have baseTrans : IsTransitive base := by
    constructor
    intro y hy x hx
    have inC : x ∈ C := by
      rcases mem_insert.mp hy with rfl | hy
      · exact subset x.val hx
      · rcases mem_insert.mp hy with rfl | hy
        · exact hx
        · exact cTrans.transitive y hy x hx
    exact mem_insert.mpr (.inr (mem_insert.mpr (.inr inC)))
  have aInside : a ∈ H := aH
  have baseSub : base ⊆ H := by
    intro y hy
    rcases mem_insert.mp hy with rfl | hy
    · exact aInside
    · rcases mem_insert.mp hy with rfl | hy
      · exact cH
      · exact cSub y hy
  let cH' : Domain R H := ⟨C, cH⟩
  let aH' : Domain R H := ⟨a, aInside⟩
  have cFixed : (e cH').val = C := collapse.fixes_transitive_subset baseTrans baseSub
    (mem_insert.mpr (.inr (mem_insert.mpr (.inl rfl)))) (reads cH')
  have aFixed : (e aH').val = a := collapse.fixes_transitive_subset baseTrans baseSub
    (mem_insert.mpr (.inl rfl)) (reads aH')
  have cT : C ∈ T := cFixed ▸ (e cH').property
  have aT : a ∈ T := aFixed ▸ (e aH').property
  refine ⟨T, cT, aT, collapse.transitive, ?_, ?_⟩
  · intro δ inside
    exact OpenTuring.Theory.I0.Iteration.carrierTheta_bounds_surjection least δ
      (collapse.transitive.transitive δ.val inside) collapsedChart collapsedOnto
  · intro φ
    have comparison := truth φ (![cH', aH'] : Fin 2 → Domain R H)
    have left : (fun x : Domain R H => (⟨x.val, sub _ x.property⟩ : Domain R S)) ∘ ![cH', aH'] =
        (![⟨C, baseIn⟩, ⟨a, paramIn⟩] : Fin 2 → Domain R S) := by
      funext i
      fin_cases i <;> rfl
    have right : e ∘ ![cH', aH'] = (![⟨C, cT⟩, ⟨a, aT⟩] : Fin 2 → Domain R T) := by
      funext i
      fin_cases i
      · exact Subtype.ext cFixed
      · exact Subtype.ext aFixed
    rw [left, right] at comparison
    exact comparison

end OpenTuring.SetTheory.RelativeHierarchy
