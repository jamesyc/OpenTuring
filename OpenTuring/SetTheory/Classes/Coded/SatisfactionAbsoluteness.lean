module
public import OpenTuring.SetTheory.Coding.CarrierSatisfaction
public import OpenTuring.SetTheory.Classes.Coded.TupleSemantics
public import OpenTuring.SetTheory.Classes.Coded.WordCodes

public section

open OpenTuring.SetTheory.Classes (DefinedSubset definableSubsets mem_definableSubsets)

open OpenTuring.SetTheory.Recursion

open OpenTuring.OmegaInterpretation OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Classes (TransitiveClass)
namespace OpenTuring.SetTheory.RelativeHierarchy

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Coding.FormulaWords
open OpenTuring.SetTheory (PreservesSatisfactionOn)
open OpenTuring.SetTheory.Coding.SetAssignments (ReadsTuple PreservesSatisfaction CodedElementary mem_universe at_iff_mem_kpair)

open OpenTuring.SetTheory.Rank (cumulativeLevel)

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {P : V → Prop} [TransitiveClass P] [Nonempty (Subtype P)] [(Subtype P)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

local notation "Point" => Subtype P

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] [Nonempty Point] [Point↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
private theorem class_member_iff (a b : Point) : a ∈ b ↔ a.val ∈ b.val := Iff.rfl

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] [Nonempty (Subtype P)] [(Subtype P)↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
private theorem bounded_exists_iff (a : Point) (P : Point → Prop) (Q : V → Prop)
    (agrees : ∀ x, P x ↔ Q x.val) : (∃ x ∈ a, P x) ↔ ∃ x ∈ a.val, Q x :=
  ⟨fun ⟨x, hx, h⟩ => ⟨x.val, hx, (agrees x).mp h⟩,
    fun ⟨x, hx, h⟩ => ⟨⟨x, TransitiveClass.mem a.property hx⟩, hx, (agrees _).mpr h⟩⟩

theorem class_sUnion_val (a : Point) : (⋃ˢ a).val = ⋃ˢ a.val := TransitiveClass.sUnion_val a

private theorem class_sInter_val (a : Point) : (⋂ˢ a).val = ⋂ˢ a.val := by
  apply mem_ext_iff.mpr
  intro z
  rw [mem_sInter_iff]
  constructor
  · intro h
    let p : Point := ⟨z, TransitiveClass.mem (⋂ˢ a).property h⟩
    obtain ⟨populated, each⟩ := mem_sInter_iff.mp (show p ∈ ⋂ˢ a from h)
    obtain ⟨y, hy⟩ := populated.nonempty
    exact ⟨⟨y.val, hy⟩, fun q hq => each ⟨q, TransitiveClass.mem a.property hq⟩ hq⟩
  · rintro ⟨populated, each⟩
    obtain ⟨y, hy⟩ := populated.nonempty
    let q : Point := ⟨y, TransitiveClass.mem a.property hy⟩
    let p : Point := ⟨z, TransitiveClass.mem q.property (each y hy)⟩
    exact (mem_sInter_iff.mpr ⟨⟨q, hy⟩, fun x hx => each x.val hx⟩ : p ∈ ⋂ˢ a)

private theorem class_sep_val (a : Point) (P : Point → Prop) (Q : V → Prop)
    (pDef : ℒₛₑₜ-predicate P) (qDef : ℒₛₑₜ-predicate[V] Q)
    (agrees : ∀ x, P x ↔ Q x.val) : (sep a P pDef).val = sep a.val Q qDef := by
  apply mem_ext_iff.mpr
  intro z
  rw [mem_sep_iff]
  constructor
  · intro h
    let p : Point := ⟨z, TransitiveClass.mem (sep a P pDef).property h⟩
    obtain ⟨bounded, selected⟩ := mem_sep_iff.mp (show p ∈ sep a P pDef from h)
    exact ⟨bounded, (agrees p).mp selected⟩
  · rintro ⟨bounded, selected⟩
    let p : Point := ⟨z, TransitiveClass.mem a.property bounded⟩
    exact (mem_sep_iff.mpr ⟨bounded, (agrees p).mpr selected⟩ : p ∈ sep a P pDef)

theorem class_pi1_val (a : Point) : (kpair.π₁ a).val = kpair.π₁ a.val := by
  simp only [kpair.π₁, class_sUnion_val, class_sInter_val]

private theorem class_pi2_val (a : Point) : (kpair.π₂ a).val = kpair.π₂ a.val := by
  unfold kpair.π₂
  rw [class_sUnion_val]
  let localPred (x : Point) := x ∈ ⋂ˢ a → ⋃ˢ a = ⋂ˢ a
  let ambientPred (x : V) := x ∈ ⋂ˢ a.val → ⋃ˢ a.val = ⋂ˢ a.val
  have localDef : ℒₛₑₜ-predicate localPred := by unfold localPred; definability
  have ambientDef : ℒₛₑₜ-predicate ambientPred := by unfold ambientPred; definability
  have agrees (x : Point) : localPred x ↔ ambientPred x.val := by
    simp only [localPred, ambientPred, class_member_iff, Subtype.ext_iff, class_sUnion_val, class_sInter_val]
  rw [class_sep_val (⋃ˢ a) localPred ambientPred localDef ambientDef agrees, class_sUnion_val]

variable [TransitiveClass.ContainsOmega P]

omit [TransitiveClass.ContainsOmega P] in
private theorem numeral_val (n : Nat) : (OfNat.ofNat n : Point).val = (OfNat.ofNat n : V) :=
  TransitiveClass.ofNat_val n

private theorem class_formula_node_iff (word index : Point) :
    IsFormulaNode word index ↔ IsFormulaNode word.val index.val := by
  have zero : (0 : Point).val = (0 : V) := numeral_val 0
  have one : (1 : Point).val = (1 : V) := numeral_val 1
  have two : (2 : Point).val = (2 : V) := numeral_val 2
  have three : (3 : Point).val = (3 : V) := numeral_val 3
  have four : (4 : Point).val = (4 : V) := numeral_val 4
  have five : (5 : Point).val = (5 : V) := numeral_val 5
  simp only [IsFormulaNode, nodeArity, nodeKind, firstOperand, secondOperand, class_member_iff,
    Subtype.ext_iff, class_pi1_val, class_pi2_val, class_znth_val, (TransitiveClass.omega_val (TransitiveClass.ContainsOmega.omega_mem (P := P))), TransitiveClass.succ_val,
    zero, one, two, three, four, five]

theorem class_formula_word_iff (word : Point) : IsFormulaWord word ↔ IsFormulaWord word.val := by
  have finite : lh word ∈ (ω : Point) ↔ lh word.val ∈ (ω : V) := by
    simp only [class_member_iff, class_lh_val, (TransitiveClass.omega_val (TransitiveClass.ContainsOmega.omega_mem (P := P)))]
  have nodes : (∀ i ∈ lh word, IsFormulaNode word i) ↔ ∀ i ∈ lh word.val, IsFormulaNode word.val i := by
    constructor
    · intro law i hi
      have present : i ∈ (lh word).val := (class_lh_val word).symm ▸ hi
      exact (class_formula_node_iff word ⟨i, TransitiveClass.mem (lh word).property present⟩).mp (law _ present)
    · intro law i hi
      exact (class_formula_node_iff word i).mpr (law _ (class_lh_val word ▸ hi))
  exact and_congr (class_seq_iff word) (and_congr finite nodes)

omit [TransitiveClass.ContainsOmega P] in
private theorem class_nodeArity_val (word index : Point) : (nodeArity word index).val = nodeArity word.val index.val := by
  simp only [nodeArity, class_pi1_val, class_znth_val]

omit [TransitiveClass.ContainsOmega P] in
private theorem class_node_satisfies_iff (d word index table args : Point) :
    NodeSatisfies d word index table args ↔ NodeSatisfies d.val word.val index.val table.val args.val := by
  simp only [NodeSatisfies, nodeKind, firstOperand, secondOperand, class_member_iff, Subtype.ext_iff,
    TransitiveClass.ofNat_val, class_seqCons_val, class_pi1_val, class_pi2_val, class_znth_val]
  refine or_congr Iff.rfl (or_congr Iff.rfl (or_congr Iff.rfl (or_congr ?_ ?_)))
  · exact and_congr Iff.rfl (bounded_exists_iff d _ _ (fun _ => Iff.rfl))
  · exact and_congr Iff.rfl (bounded_exists_iff d _ _ (fun _ => Iff.rfl))

private theorem class_evaluation_val {d word table : Point} (ev : EvaluationPrefix d word (lh word) table) :
    EvaluationPrefix d.val word.val (lh word.val) table.val := by
  refine ⟨(class_seq_iff table).mp ev.sequence,
    (class_lh_val table).symm.trans ((congrArg Subtype.val ev.length).trans (class_lh_val word)), ?_⟩
  intro i hi args
  have inside : i ∈ (lh word).val := (class_lh_val word).symm ▸ hi
  let index : Point := ⟨i, TransitiveClass.mem (lh word).property inside⟩
  have agrees (a : Point) := ev.evaluates index inside a
  have read (a : Point) : a.val ∈ znth table.val i ↔ a.val ∈ tupleUniverse d.val ∧
      lh a.val = nodeArity word.val i ∧ NodeSatisfies d.val word.val i table.val a.val := by
    have tuple : a.val ∈ (tupleUniverse d).val ↔ a.val ∈ tupleUniverse d.val := class_tuple_iff d a
    simpa only [class_node_satisfies_iff, class_member_iff, tuple, Subtype.ext_iff,
      class_lh_val, class_nodeArity_val, class_znth_val, index] using agrees a
  constructor
  · intro h
    have member : args ∈ (znth table index).val := (class_znth_val table index).symm ▸ h
    exact (read ⟨args, TransitiveClass.mem (znth table index).property member⟩).mp h
  · intro h
    exact (read ⟨args, tuple_in_class d h.1⟩).mpr h

theorem class_satisfies_iff {d word index args : Point} (wf : IsFormulaWord word) :
    Satisfies d word index args ↔ Satisfies d.val word.val index.val args.val := by
  obtain ⟨table, ev⟩ := evaluation_exists d wf
  rw [Satisfies.iff_mem wf ev, Satisfies.iff_mem ((class_formula_word_iff word).mp wf) (class_evaluation_val ev)]
  simp only [class_member_iff, class_znth_val]

omit [TransitiveClass.ContainsOmega P] in
private theorem class_readsTuple_iff {g args images : Point} :
    ReadsTuple g args images ↔ ReadsTuple g.val args.val images.val := by
  constructor
  · intro reads
    refine ⟨(class_seq_iff images).mp reads.sequence, ?_, ?_⟩
    · simpa only [class_lh_val] using congrArg Subtype.val reads.length
    · intro i hi
      have inside : i ∈ (lh args).val := (class_lh_val args).symm ▸ hi
      let index : Point := ⟨i, TransitiveClass.mem (lh args).property inside⟩
      have edge := (class_at_iff g (znth args index) (znth images index)).mp (reads.each index inside)
      simpa only [class_znth_val, index] using edge
  · intro reads
    refine ⟨(class_seq_iff images).mpr reads.sequence, Subtype.ext (by simpa only [class_lh_val] using reads.length), ?_⟩
    intro i hi
    apply (class_at_iff g (znth args i) (znth images i)).mpr
    have inside : i.val ∈ lh args.val := class_lh_val args ▸ (show i.val ∈ (lh args).val from hi)
    simpa only [class_znth_val] using reads.each i.val inside

theorem class_preservesSatisfactionOn_of_ambient {A d target g : Point}
    (preserves : PreservesSatisfactionOn A.val d.val target.val g.val) :
    PreservesSatisfactionOn A d target g := by
  intro word formed index inside args tuple images reads
  have arity : lh args.val = nodeArity word.val index.val := by
    simpa only [class_lh_val, class_nodeArity_val] using congrArg Subtype.val tuple.2.1
  have inDomain : range args.val ⊆ A.val :=
    class_range_val args ▸ (TransitiveClass.subset_iff (range args) A).mp tuple.2.2
  have transferred := preserves word.val ((class_formula_word_iff word).mp formed) index.val
    (class_lh_val word ▸ inside) args.val ⟨(class_seq_iff args).mp tuple.1, arity, inDomain⟩
    images.val (class_readsTuple_iff.mp reads)
  exact (class_satisfies_iff formed).trans (transferred.trans (class_satisfies_iff formed).symm)

theorem class_preservesSatisfaction_of_ambient {d target g : Point}
    (preserves : PreservesSatisfaction d.val target.val g.val) : PreservesSatisfaction d target g :=
  class_preservesSatisfactionOn_of_ambient (A := d) preserves

/-- A graph belonging to the class retains its coded elementarity on a
set belonging to the class. This includes all internally finite formulas. -/
theorem class_codedElementary_of_ambient {d g : Point} (coded : CodedElementary d.val g.val) :
    CodedElementary d g := by
  refine ⟨(mem_universe d g).mpr ?_, class_preservesSatisfaction_of_ambient coded.2⟩
  have map := (mem_universe d.val g.val).mp coded.1
  refine ⟨fun p hp s hs x hx => map.1 p.val hp s.val hs x.val hx, ?_⟩
  intro x
  obtain ⟨y, hy, unique⟩ := map.2 ⟨x.val, x.property⟩
  have entry := (at_iff_mem_kpair g.val x.val y).mp hy
  have inRange : y ∈ (range g).val := (class_range_val g).symm ▸ mem_range_of_kpair_mem entry
  let value : Point := ⟨y, TransitiveClass.mem (range g).property inRange⟩
  exact ⟨value, (class_at_iff g x.val value).mpr hy,
    fun z hz => Subtype.ext (unique z.val ((class_at_iff g x.val z).mp hz))⟩

private theorem lift_definition (d word : Point) {x i args : V}
    (formed : IsFormulaWord word.val) (indexIn : i ∈ lh word.val)
    (tupleIn : args ∈ tupleUniverse d.val) (arity : nodeArity word.val i = SetTheory.succ (lh args))
    (reads : ∀ a ∈ d.val, a ∈ x ↔ Satisfies d.val word.val i (args ⁀' a)) :
    IsFormulaWord word ∧ ∃ j ∈ lh word, ∃ tuple ∈ tupleUniverse d,
      nodeArity word j = SetTheory.succ (lh tuple) ∧
      ∀ a ∈ d, a.val ∈ x ↔ Satisfies d word j (tuple ⁀' a) := by
  have localWf := (class_formula_word_iff word).mpr formed
  have inside : i ∈ (lh word).val := (class_lh_val word).symm ▸ indexIn
  let index : Point := ⟨i, TransitiveClass.mem (lh word).property inside⟩
  let tuple : Point := ⟨args, tuple_in_class d tupleIn⟩
  refine ⟨localWf, index, inside, tuple, (class_tuple_iff d tuple).mpr tupleIn, ?_, fun a ha => ?_⟩
  · apply Subtype.ext
    simpa only [class_nodeArity_val, TransitiveClass.succ_val, class_lh_val] using arity
  · exact (reads _ ha).trans ((class_satisfies_iff localWf).trans (by rw [class_seqCons_val])).symm

theorem carrier_definition (C : Point) (γ : Ordinal V) (closed : OpenTuring.SetTheory.Rank.SuccClosed γ)
    (naturals : (ω : V) ⊆ cumulativeLevel (γ : V)) (carrier : C.val = cumulativeLevel (γ.succ : V))
    {d : Point} {x : V} (definition : DefinedSubset x d.val) :
    ∃ w ∈ C, IsFormulaWord w ∧ ∃ i ∈ lh w, ∃ args ∈ tupleUniverse d,
      nodeArity w i = SetTheory.succ (lh args) ∧
      ∀ a ∈ d, a.val ∈ x ↔ Satisfies d w i (args ⁀' a) := by
  obtain ⟨w, inX, wf, i, hi, params, good, arity, holds⟩ := defined_subset_carrier_word γ closed naturals definition
  have inC : w ∈ C.val := carrier.symm ▸ inX
  let word : Point := ⟨w, TransitiveClass.mem C.property inC⟩
  exact ⟨word, inC, lift_definition d word wf hi good arity holds⟩

/-- Normalized formula words are finite sequences of records of natural
numbers, so they belong to every transitive ZF model containing ω. -/
theorem numeric_word_in_class {w : V} (formed : IsFormulaWord w) (numeric : NumericWord w) : P w := by
  let wNat := (ω : Point)
  let records := wNat ×ˢ (wNat ×ˢ (wNat ×ˢ wNat))
  have omegaValue : wNat.val = (ω : V) :=
    TransitiveClass.omega_val (TransitiveClass.ContainsOmega.omega_mem (P := P))
  have recordsValue : records.val = (ω : V) ×ˢ ((ω : V) ×ˢ ((ω : V) ×ˢ (ω : V))) := by
    simp only [records, class_product_val, omegaValue]
  apply tuple_in_class records
  apply (OpenTuring.SetTheory.Coding.FormulaWords.mem_tupleUniverse _ _).mpr
  refine ⟨formed.1, formed.2.1, fun z hz => ?_⟩
  obtain ⟨i, entry⟩ := mem_range_iff.mp hz
  obtain ⟨a, ha, b, hb, c, hc, d, hd, shape⟩ := numeric i (formed.1.lt_lh_of_mem entry)
  rw [recordsValue, ← formed.1.znth_eq_of_mem entry, shape, nodeRecord]
  exact mem_prod_iff.mpr ⟨a, ha, _, mem_prod_iff.mpr ⟨b, hb, _, mem_prod_iff.mpr ⟨c, hc, d, hd, rfl⟩, rfl⟩, rfl⟩

/-- Coded preservation of satisfaction is absolute for set functions
between two sets of a transitive ZF class with the ambient naturals. -/
theorem class_preservesSatisfactionOn_iff {A d target g : Point} (function : g ∈ target ^ A) :
    PreservesSatisfactionOn A d target g ↔ PreservesSatisfactionOn A.val d.val target.val g.val := by
  refine ⟨?_, class_preservesSatisfactionOn_of_ambient⟩
  intro preserves w wf i hi args tuple images reads
  let ωRank := Ordinal.ω (V := V)
  have closed : OpenTuring.SetTheory.Rank.SuccClosed ωRank := fun _ below => ω_succ_closed below
  obtain ⟨u, _, uf, length, arities, numeric, truth⟩ :=
    formula_word_in_carrier ωRank closed (OpenTuring.SetTheory.Rank.ordinal_subset_level ωRank) wf
  let word : Point := ⟨u, numeric_word_in_class uf numeric⟩
  have formed : IsFormulaWord word := (class_formula_word_iff word).mpr uf
  have within : i ∈ (lh word).val := (class_lh_val word).symm ▸ length.symm ▸ hi
  let index : Point := ⟨i, TransitiveClass.mem (lh word).property within⟩
  have finite : lh args ∈ (ω : V) := tuple.2.1.symm ▸ (wf.2.2 i hi).1
  let labels : Point := ⟨args, tuple_in_class A ((mem_tupleUniverse _ _).mpr ⟨tuple.1, finite, tuple.2.2⟩)⟩
  have ambientFunction := (class_function_iff g A target).mp function
  have imageBounds : range images ⊆ target.val := by
    intro y hy
    obtain ⟨j, entry⟩ := mem_range_iff.mp hy
    have slot : j ∈ lh args := reads.length ▸ reads.sequence.lt_lh_of_mem entry
    have atY := reads.each j slot
    rw [reads.sequence.znth_eq_of_mem entry] at atY
    exact (mem_of_mem_functions ambientFunction ((at_iff_mem_kpair _ _ _).mp atY)).2
  let values : Point := ⟨images, tuple_in_class target
    ((mem_tupleUniverse _ _).mpr ⟨reads.sequence, reads.length.symm ▸ finite, imageBounds⟩)⟩
  have localTuple : Tuple A labels (nodeArity word index) := by
    refine ⟨(class_seq_iff labels).mpr tuple.1, ?_,
      (TransitiveClass.subset_iff (range labels) A).mpr ((class_range_val labels).symm ▸ tuple.2.2)⟩
    apply Subtype.ext
    rw [class_lh_val, class_nodeArity_val]
    exact tuple.2.1.trans (arities i hi).symm
  have localReads : ReadsTuple g labels values := class_readsTuple_iff.mpr reads
  exact (truth d.val i args).symm.trans ((class_satisfies_iff formed).symm.trans
    ((preserves word formed index within labels localTuple values localReads).trans
      ((class_satisfies_iff formed).trans (truth target.val i images))))

theorem class_preservesSatisfaction_iff {d target g : Point} (function : g ∈ target ^ d) :
    PreservesSatisfaction d target g ↔ PreservesSatisfaction d.val target.val g.val :=
  class_preservesSatisfactionOn_iff (d := d) function

theorem class_numeric_definition {d : Point} {x : V} (definition : DefinedSubset x d.val) :
    ∃ w : Point, NumericWord w.val ∧ IsFormulaWord w ∧ ∃ i ∈ lh w, ∃ args ∈ tupleUniverse d,
      nodeArity w i = SetTheory.succ (lh args) ∧
      ∀ a ∈ d, a.val ∈ x ↔ Satisfies d w i (args ⁀' a) := by
  obtain ⟨w, wf, i, hi, params, good, arity, reads⟩ := definition
  let height := Ordinal.ω (V := V)
  have closed : OpenTuring.SetTheory.Rank.SuccClosed height := fun _ below => ω_succ_closed below
  obtain ⟨u, _, uf, length, arities, numeric, eval⟩ :=
    formula_word_in_carrier height closed (OpenTuring.SetTheory.Rank.ordinal_subset_level height) wf
  let word : Point := ⟨u, numeric_word_in_class uf numeric⟩
  exact ⟨word, numeric, lift_definition d word uf (length.symm ▸ hi) good ((arities i hi).trans arity)
    (fun a ha => (reads a ha).trans (eval d.val i (params ⁀' a)).symm)⟩

/-- Definable subsets of a set are absolute between transitive ZF
models with the same ω. Normalized words supply the witnesses. -/
theorem definableSubsets_val (d : Point) : (definableSubsets d).val = definableSubsets d.val := by
  apply mem_ext_iff.mpr
  intro x
  rw [mem_definableSubsets]
  constructor
  · intro found
    let y : Point := ⟨x, TransitiveClass.mem (definableSubsets d).property found⟩
    obtain ⟨sub, w, wf, i, hi, params, good, arity, holds⟩ := (mem_definableSubsets y d).mp found
    refine ⟨(TransitiveClass.subset_iff y d).mp sub, w.val, (class_formula_word_iff w).mp wf, i.val,
      class_lh_val w ▸ hi, params.val, (class_tuple_iff d params).mp good, ?_, ?_⟩
    · simpa only [class_nodeArity_val, TransitiveClass.succ_val, class_lh_val] using congrArg Subtype.val arity
    · intro a ha
      let p : Point := ⟨a, TransitiveClass.mem d.property ha⟩
      simpa only [class_member_iff, class_satisfies_iff wf, class_seqCons_val] using holds p ha
  · rintro ⟨sub, h⟩
    obtain ⟨word, _, localWf, index, inside, tuple, good, arity, holds⟩ := class_numeric_definition h
    let selected (p : Point) := Satisfies d word index (tuple ⁀' p)
    have defined : ℒₛₑₜ-predicate selected := by
      have sat := (satisfies_defines (V := Point)).to_definable
      unfold selected
      definability
    let y := sep d selected defined
    have equivalent : y.val = x := by
      apply mem_ext_iff.mpr
      intro a
      have reads (p : Point) (hp : p ∈ d) : p ∈ y ↔ p.val ∈ x := by
        rw [show y = sep d selected defined from rfl, mem_sep_iff, and_iff_right hp]
        exact (holds _ hp).symm
      exact ⟨fun ha => (reads ⟨a, TransitiveClass.mem y.property ha⟩ ((mem_sep_iff.mp ha).1)).mp ha,
        fun ha => (reads ⟨a, TransitiveClass.mem d.property (sub a ha)⟩ (sub a ha)).mpr ha⟩
    have member : y ∈ definableSubsets d := by
      apply (mem_definableSubsets y d).mpr
      refine ⟨fun p hp => (mem_sep_iff.mp hp).1, word, localWf, index, inside, tuple, good, arity, fun a ha => ?_⟩
      rw [show y = sep d selected defined from rfl, mem_sep_iff, and_iff_right ha]
    exact equivalent ▸ member

end OpenTuring.SetTheory.RelativeHierarchy
