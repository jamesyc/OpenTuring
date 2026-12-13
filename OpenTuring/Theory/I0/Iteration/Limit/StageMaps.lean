module
public import OpenTuring.SetTheory.Classes.TransitiveClassStages
public import OpenTuring.Theory.I0.Iteration.Limit.CollapseClassIdentification
public import OpenTuring.SetTheory.Classes.Coded.MapOperations

public section

open OpenTuring.SetTheory.Classes (class_mem relativeConstructibleStage relativeConstructibleStage_defines)

open OpenTuring.SetTheory.Recursion

open OpenTuring.OmegaInterpretation OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Classes (TransitiveClass)
open OpenTuring.SetTheory.Graphs

open OpenTuring.SetTheory.Classes (ConstructiblePoint basePoint)

namespace OpenTuring.Theory.I0.Iteration

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.FirstOrder.MembershipFragment (Elementary)

open OpenTuring.SetTheory.Coding.SetAssignments (PreservesSatisfaction at_iff_mem_kpair)

open OpenTuring.SetTheory.Rank (cumulativeLevel)
open OpenTuring.SetTheory.Coding.FormulaWords
open OpenTuring.SetTheory.RelativeHierarchy
open OpenTuring.SetTheory.Graphs

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] {X U : V}
variable [(ConstructiblePoint X)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

local notation "Point" => ConstructiblePoint X

theorem fixes_constructible_stage {j : Point → Point} (elementary : Elementary (· ∈ ·) j)
    {C index : Point} (fixCarrier : j C = C) (fixIndex : j index = index) :
    j (relativeConstructibleStage C index) = relativeConstructibleStage C index := by
  have mapped := SetTheoryMap.preservesFunction elementary relativeConstructibleStage_defines ![C,index]
  change j (relativeConstructibleStage C index) = relativeConstructibleStage (j C) (j index) at mapped
  rwa [fixCarrier, fixIndex] at mapped

private theorem map_finite_sequence {j : Point → Point} (elementary : Elementary (· ∈ ·) j)
    (fixed : ∀ x ∈ (ω : Point), j x = x) {f : Point} (seq : Seq f) (finite : lh f ∈ (ω : Point)) :
    Seq (j f) ∧ lh (j f) = lh f ∧ ∀ i ∈ lh f, znth (j f) i = j (znth f i) := by
  exact SetTheoryMap.sequence elementary seq (fixed (lh f) finite) fun i hi =>
    fixed i ((show IsTransitive (ω : Point) from inferInstance).transitive (lh f) finite i hi)

private theorem map_pair {j : Point → Point} (elementary : Elementary (· ∈ ·) j) (x y : Point) :
    j (⟨x, y⟩ₖ : Point) = ⟨j x, j y⟩ₖ :=
  SetTheoryMap.preservesFunction elementary kpair.defined ![x, y]

theorem fixes_numeric_word {j : Point → Point} (elementary : Elementary (· ∈ ·) j)
    (fixed : ∀ x ∈ (ω : Point), j x = x) (w : Point) (formed : IsFormulaWord w.val)
    (numerical : NumericWord w.val) : j w = w := by
  have localWord := (class_formula_word_iff w).mpr formed
  obtain ⟨seq, length, points⟩ := map_finite_sequence elementary fixed localWord.1 localWord.2.1
  apply seq.lh_ext localWord.1 length
  intro i x y ix iy
  have hi : i ∈ lh w := localWord.1.lt_lh_of_mem iy
  have needed : i.val ∈ lh w.val := class_lh_val w ▸ (show i.val ∈ (lh w).val from hi)
  obtain ⟨n, hn, tag, ht, a, ha, b, hb, shape⟩ := numerical i.val needed
  let nat (t : V) (finite : t ∈ (ω : V)) : Point :=
    ⟨t, class_mem (OpenTuring.SetTheory.Classes.ordinal_in_class X (Ordinal.ω (V := V))) finite⟩
  have natFixed (t : V) (finite : t ∈ (ω : V)) : j (nat t finite) = nat t finite := by
    apply fixed
    change t ∈ (ω : Point).val
    rwa [(TransitiveClass.omega_val TransitiveClass.ContainsOmega.omega_mem)]
  have record : znth w i = nodeRecord (nat n hn) (nat tag ht) (nat a ha) (nat b hb) := by
    apply Subtype.ext
    rw [class_znth_val, nodeRecord]
    simpa only [nodeRecord, nat, class_kpair_val] using shape
  have fixedRecord : j (znth w i) = znth w i := by
    rw [record]
    simp only [nodeRecord, map_pair elementary, natFixed]
  rw [← seq.znth_eq_of_mem ix, ← localWord.1.znth_eq_of_mem iy, points i hi, fixedRecord]

/-- A self-map of the relative constructible class induces exact
set-sized stage graphs preserving internally coded satisfaction. -/
theorem stage_graphs_from_self (γ : Ordinal V) (closed : OpenTuring.SetTheory.Rank.SuccClosed γ)
    (naturals : (ω : V) ⊆ cumulativeLevel (γ : V)) (carrier : X = cumulativeLevel (γ.succ : V))
    {j : Point → Point} (elementary : Elementary (· ∈ ·) j)
    (map : ∀ x y, MapAt X U x.val y ↔ y = (j x).val)
    (fixCarrier : j (basePoint X) = basePoint X)
    (fixNatural : ∀ x ∈ (ω : Point), j x = x) :
    OpenTuring.Theory.I0.elementaryOnConstructibleStagesDef.Evalb ![X, U] := by
  apply (stage_graphs X U).mpr
  intro a aOrdinal
  let base : Point := basePoint X
  let α : Point := ⟨a, OpenTuring.SetTheory.Classes.ordinal_in_class X aOrdinal.toOrdinal⟩
  let β := j α
  have ord : IsOrdinal α := (TransitiveClass.ordinal_iff α).mpr aOrdinal
  have ordImage : IsOrdinal β := (SetTheoryMap.relation elementary IsOrdinal.defined ![α]).mp ord
  have ambientOrdinal := (TransitiveClass.ordinal_iff β).mp ordImage
  let S := relativeConstructibleStage base α
  let T := relativeConstructibleStage base β
  have relativeMap := SetTheoryMap.preservesFunction elementary relativeConstructibleStage_defines ![base, α]
  change j S = relativeConstructibleStage (j base) β at relativeMap
  rw [show j base = base from fixCarrier] at relativeMap
  have transitive : IsTransitive X := carrier.symm ▸ OpenTuring.SetTheory.Rank.level_transitive γ.succ
  have src : S.val = relativeConstructibleStage X a :=
    TransitiveClass.stage_val_at_ambient_ordinal base transitive (OpenTuring.SetTheory.Classes.ordinal_in_class X) aOrdinal.toOrdinal
  have dst : T.val = relativeConstructibleStage X β.val :=
    TransitiveClass.stage_val_at_ambient_ordinal base transitive (OpenTuring.SetTheory.Classes.ordinal_in_class X) ambientOrdinal.toOrdinal
  have onStage (x : Point) (hx : x ∈ S) : j x ∈ T := by
    have h := (elementary.mem_iff x S).mp hx
    rwa [relativeMap] at h
  have target (x : V) (inside : x ∈ S.val) (y : V) (edge : MapAt X U x y) : y ∈ T.val := by
    let pt : Point := ⟨x, class_mem S.property inside⟩
    exact ((map pt y).mp edge).symm ▸ onStage pt inside
  have total (x : V) (inside : x ∈ S.val) : ∃! y, MapAt X U x y := by
    let pt : Point := ⟨x, class_mem S.property inside⟩
    exact ⟨(j pt).val, (map pt _).mpr rfl, fun y hy => (map pt y).mp hy⟩
  obtain ⟨g, fn, edges⟩ := relation_graph_exists S.val T.val (MapAt X U) (map_at_definable X U) total target
  have restriction : Restricts X U S.val T.val g :=
    ⟨fn, fun x hx y => (at_iff_mem_kpair g x y).trans (edges x hx y)⟩
  have coded : PreservesSatisfaction S.val T.val g := by
    intro word wf i ih args tuple images reads
    obtain ⟨w, wIn, shape, sameLen, sameArity, numerical, sameTruth⟩ :=
      formula_word_in_carrier γ closed naturals wf
    have insideBase : w ∈ base.val := by
      change w ∈ X
      rwa [carrier]
    let f : Point := ⟨w, class_mem base.property insideBase⟩
    let index : Point := ⟨i, class_mem (OpenTuring.SetTheory.Classes.ordinal_in_class X (Ordinal.ω (V := V)))
      ((show IsTransitive (ω : V) from inferInstance).transitive (lh word) wf.2.1 i ih)⟩
    have indexFixed : j index = index := by
      apply fixNatural
      change index.val ∈ (ω : Point).val
      rw [(TransitiveClass.omega_val TransitiveClass.ContainsOmega.omega_mem)]
      exact (show IsTransitive (ω : V) from inferInstance).transitive (lh word) wf.2.1 i ih
    have wordFixed : j f = f := fixes_numeric_word elementary fixNatural f shape numerical
    have arityNat := (wf.2.2 i ih).1
    have argsFinite : lh args ∈ (ω : V) := tuple.2.1.symm ▸ arityNat
    let labels : Point := ⟨args, tuple_in_class S ((mem_tupleUniverse S.val args).mpr ⟨tuple.1, argsFinite, tuple.2.2⟩)⟩
    have labelsIn : labels ∈ tupleUniverse S := (class_tuple_iff S labels).mpr
      ((mem_tupleUniverse S.val args).mpr ⟨tuple.1, argsFinite, tuple.2.2⟩)
    obtain ⟨labelsSeq, labelsFinite, _⟩ := (mem_tupleUniverse S labels).mp labelsIn
    obtain ⟨imageSeq, imageLen, imageAt⟩ := map_finite_sequence elementary fixNatural labelsSeq labelsFinite
    have targetSeq := (class_seq_iff (j labels)).mp imageSeq
    have targetLen : lh (j labels).val = lh args :=
      (class_lh_val (j labels)).symm.trans ((congrArg Subtype.val imageLen).trans (class_lh_val labels))
    have imagesMap : images = (j labels).val := by
      apply reads.sequence.lh_ext targetSeq (reads.length.trans targetLen.symm)
      intro k y z ky kz
      have ki : k ∈ lh args := reads.length ▸ reads.sequence.lt_lh_of_mem ky
      let slot : Point := ⟨k, class_mem (lh labels).property ((class_lh_val labels).symm ▸ ki)⟩
      have slotIn : slot ∈ lh labels := by
        change k ∈ (lh labels).val
        rwa [class_lh_val]
      have aIn : znth args k ∈ S.val := tuple.2.2 _ (mem_range_of_kpair_mem (tuple.1.znth ki))
      have edge := (restriction.2 _ aIn _).mp (reads.each k ki)
      have origin := class_znth_val labels slot
      have mapAt : MapAt X U (znth labels slot).val (znth images k) :=
        origin.symm ▸ edge
      have value := (map (znth labels slot) _).mp mapAt
      have computes : znth (j labels).val k = znth images k :=
        (class_znth_val (j labels) slot).symm.trans ((congrArg Subtype.val (imageAt slot slotIn)).trans value.symm)
      exact (reads.sequence.znth_eq_of_mem ky).symm.trans (computes.symm.trans (targetSeq.znth_eq_of_mem kz))
    have classWord := (class_formula_word_iff f).mpr shape
    have transfer := SetTheoryMap.relation elementary (satisfies_defines (V := Point)) ![S, f, index, labels]
    change Satisfies S f index labels ↔ Satisfies (j S) (j f) (j index) (j labels) at transfer
    rw [relativeMap, wordFixed, indexFixed] at transfer
    rw [imagesMap]
    exact (sameTruth S.val i args).symm.trans ((class_satisfies_iff classWord).symm.trans
      (transfer.trans ((class_satisfies_iff classWord).trans (sameTruth T.val i (j labels).val))))
  refine ⟨β.val, g, ambientOrdinal, (map α _).mpr rfl, ?_, ?_, ?_⟩
  · exact src ▸ dst ▸ (map S T.val).mpr (congrArg Subtype.val relativeMap.symm)
  · exact src ▸ dst ▸ restriction
  · exact src ▸ dst ▸ coded

end OpenTuring.Theory.I0.Iteration
