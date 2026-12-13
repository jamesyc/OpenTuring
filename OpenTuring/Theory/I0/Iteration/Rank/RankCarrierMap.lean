module
public import OpenTuring.SetTheory.Coding.DecodedElementarity
public import OpenTuring.SetTheory.Coding.OrdinalFormula
public import OpenTuring.Theory.I0.Iteration.Rank.RankWitnessSelection

public section

open OpenTuring.SetTheory.Classes (base_in_class class_mem)

open OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Classes (ConstructiblePoint)

namespace OpenTuring.Theory.I0.Iteration

open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Coding.AssignmentCode (At Domain Encodes)
open OpenTuring.FirstOrder.MembershipFragment (Elementary Formula)
open OpenTuring.SetTheory.Coding.SetAssignments (CodedElementary restrictedGraph)
open OpenTuring.SetTheory.Coding.SetElementarity (domainMem ordinalFormula ordinal_formula_eval)
open OpenTuring.SetTheory.Rank (cumulativeLevel)
open OpenTuring.SetTheory.RankStage OpenTuring.SetTheory.RelativeHierarchy OpenTuring.SetTheory.RelativeSetOperations
open OpenTuring.FirstOrder.MembershipFragment (rename rename_eval)

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

local notation "E" => (fun (x y : V) => x ∈ y)

abbrev RankDomain (γ : Ordinal V) := Domain E (cumulativeLevel (γ.succ.succ : V))

@[expose] def rankSubset (γ : Ordinal V) (A : V) (included : A ⊆ cumulativeLevel (γ.succ : V)) : RankDomain γ :=
  ⟨A, (OpenTuring.SetTheory.Rank.level_succ γ.succ).symm ▸ mem_power_iff.mpr included⟩

@[expose] noncomputable def rankCarrier (γ : Ordinal V) : RankDomain γ := rankSubset γ _ (subset_refl _)

@[expose] def rankElement (γ : Ordinal V) (A : V) (inside : A ∈ cumulativeLevel (γ.succ : V)) : RankDomain γ :=
  ⟨A, (OpenTuring.SetTheory.Rank.level_transitive γ.succ.succ).transitive _ (rankCarrier γ).property A inside⟩

@[expose] noncomputable def rankLower (γ : Ordinal V) : RankDomain γ :=
  rankElement γ _ ((OpenTuring.SetTheory.Rank.level_succ γ).symm ▸ self_mem_power _)

theorem rank_anchors_fixed (γ : Ordinal V) {j : RankDomain γ → RankDomain γ}
    (elementary : Elementary (domainMem (cumulativeLevel (γ.succ.succ : V))) j) :
    j (rankCarrier γ) = rankCarrier γ ∧ j (rankLower γ) = rankLower γ := by
  have transitive := OpenTuring.SetTheory.Rank.level_transitive γ.succ.succ
  have fixed : j (rankCarrier γ) = rankCarrier γ := RankStatement.largest_fixed transitive elementary (rankCarrier γ)
    (fun A h => mem_power_iff.mp (OpenTuring.SetTheory.Rank.level_succ γ.succ ▸ h))
  have union : (rankLower γ).val = ⋃ˢ (rankCarrier γ).val := by
    change cumulativeLevel (γ : V) = ⋃ˢ cumulativeLevel (γ.succ : V)
    rw [OpenTuring.SetTheory.Rank.level_succ, union_power]
  have image := preserves_union transitive elementary (out := rankLower γ) (A := rankCarrier γ) union
  rw [fixed] at image
  exact ⟨fixed, Subtype.ext (image.trans union.symm)⟩

private theorem event_measured_at_seed (γ : Ordinal V) {code : V} {j : RankDomain γ → RankDomain γ}
    (reads : Encodes E (cumulativeLevel (γ.succ.succ : V)) code j)
    (A : ConstructiblePoint (cumulativeLevel (γ.succ : V))) (sub : A.val ⊆ cumulativeLevel (γ.succ : V)) :
    A.val ∈ derivedMeasure (cumulativeLevel (γ.succ : V)) code (restrictedGraph code (cumulativeLevel (γ : V))) ↔
      restrictedGraph code (cumulativeLevel (γ : V)) ∈ (j (rankSubset γ A.val sub)).val := by
  rw [mem_derivedMeasure]
  constructor
  · rintro ⟨_, _, img, edge, hit⟩
    exact ((reads.at_iff (rankSubset γ A.val sub) img).mp edge).symm ▸ hit
  · exact fun hit => ⟨sub, A.property, _, (reads.at_iff (rankSubset γ A.val sub) _).mpr rfl, hit⟩

theorem rank_carrier_graph (γ : Ordinal V) {code x : V}
    (coded : CodedElementary (cumulativeLevel (γ.succ.succ : V)) code)
    (inside : x ∈ cumulativeLevel (γ.succ : V)) :
    ∃ z ∈ cumulativeLevel (γ.succ : V), ∀ y, At E code x y ↔ y = z := by
  obtain ⟨j, reads, elementary⟩ := coded.decoded_elementary
  let p := rankElement γ x inside
  have stays := (elementary.mem_iff p (rankCarrier γ)).mp inside
  rw [(rank_anchors_fixed γ elementary).1] at stays
  exact ⟨(j p).val, stays, fun y => (reads.at_iff p y).trans eq_comm⟩

private def rankOrdinalsFormula : Formula 2 :=
  let expr : Formula 3 := (.mem 0 2 : Formula 3).conjunction (rename ordinalFormula ![0])
  .universal ((Formula.imp (.mem 0 1) expr).conjunction (.imp expr (.mem 0 1)))

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
private theorem rankOrdinalsFormula_eval {D : V} (transitive : IsTransitive D) (v : Fin 2 → Domain E D) :
    rankOrdinalsFormula.eval (domainMem D) v ↔
      ∀ p : Domain E D, p.val ∈ (v 0).val ↔ p.val ∈ (v 1).val ∧ IsOrdinal p.val := by
  have read (p : Domain E D) : (rename ordinalFormula (![0] : Fin 1 → Fin 3)).eval (domainMem D) (Fin.cases p v) ↔
      IsOrdinal p.val := by
    rw [rename_eval, Matrix.fun_eq_vec_one (Fin.cases p v ∘ (![0] : Fin 1 → Fin 3))]
    exact ordinal_formula_eval transitive.transitive p
  simp only [rankOrdinalsFormula, Formula.eval_universal, Formula.eval_conjunction, Formula.eval, read]
  exact forall_congr' fun _ => ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.mp, h.mpr⟩⟩

/-- The ordinal height is the ordinal part of the fixed lower rank. -/
theorem rank_graph_fixes_height (γ : Ordinal V) {code : V}
    (coded : CodedElementary (cumulativeLevel (γ.succ.succ : V)) code) :
    (γ : V) ∈ cumulativeLevel (γ.succ : V) ∧ At E code (γ : V) (γ : V) := by
  have inside : (γ : V) ∈ cumulativeLevel (γ.succ : V) :=
    (OpenTuring.SetTheory.Rank.level_succ γ).symm ▸ mem_power_iff.mpr (OpenTuring.SetTheory.Rank.ordinal_subset_level γ)
  obtain ⟨j, reads, elementary⟩ := coded.decoded_elementary
  let height := rankElement γ (γ : V) inside
  let env : Fin 2 → RankDomain γ := ![height, rankLower γ]
  have before : rankOrdinalsFormula.eval (domainMem _) env := by
    apply (rankOrdinalsFormula_eval (OpenTuring.SetTheory.Rank.level_transitive γ.succ.succ) env).mpr
    intro p
    exact ⟨fun h => ⟨OpenTuring.SetTheory.Rank.ordinal_subset_level γ _ h, γ.ordinal.of_mem h⟩,
      fun ⟨h, ordinal⟩ => (OpenTuring.SetTheory.Rank.ordinal_mem_level_iff ordinal.toOrdinal γ).mp h⟩
  have agree : j ∘ env = ![j height, rankLower γ] := by
    funext i
    fin_cases i <;> first | rfl | exact (rank_anchors_fixed γ elementary).2
  have after := (elementary rankOrdinalsFormula env).mp before
  rw [agree] at after
  have correct := (rankOrdinalsFormula_eval (OpenTuring.SetTheory.Rank.level_transitive γ.succ.succ) _).mp after
  have shape : (j height).val = (γ : V) := by
    apply mem_ext_iff.mpr
    intro a
    constructor
    · intro h
      let p : RankDomain γ := ⟨a, (OpenTuring.SetTheory.Rank.level_transitive γ.succ.succ).transitive _ (j height).property a h⟩
      obtain ⟨inside, ordinal⟩ := (correct p).mp h
      exact (OpenTuring.SetTheory.Rank.ordinal_mem_level_iff ordinal.toOrdinal γ).mp inside
    · intro h
      have inLower := OpenTuring.SetTheory.Rank.ordinal_subset_level γ a h
      let p : RankDomain γ := ⟨a, (OpenTuring.SetTheory.Rank.level_transitive γ.succ.succ).transitive _ (rankLower γ).property a inLower⟩
      exact (correct p).mpr ⟨inLower, γ.ordinal.of_mem h⟩
  exact ⟨inside, (reads.at_iff height _).mpr shape⟩

/-- On the canonical carrier representatives, ultrapower membership
is precisely ambient membership. Evaluate their comparison at the seed. -/
theorem preimage_modulo_member (γ : Ordinal V) (closed : OpenTuring.SetTheory.Rank.SuccClosed γ) {code : V}
    (coded : CodedElementary (cumulativeLevel (γ.succ.succ : V)) code)
    [(ConstructiblePoint (cumulativeLevel (γ.succ : V)))↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    (a b : ConstructiblePoint (cumulativeLevel (γ.succ : V)))
    (ha : a.val ∈ cumulativeLevel (γ.succ : V)) (hb : b.val ∈ cumulativeLevel (γ.succ : V)) :
    MemberModulo (derivedMeasure (cumulativeLevel (γ.succ : V)) code (restrictedGraph code (cumulativeLevel (γ : V))))
      (preimageRepresentative (rankLowerPoint γ) a) (preimageRepresentative (rankLowerPoint γ) b) ↔ a.val ∈ b.val := by
  let W := cumulativeLevel (γ : V)
  let X := cumulativeLevel (γ.succ : V)
  let D := cumulativeLevel (γ.succ.succ : V)
  let seed := restrictedGraph code W
  let U := derivedMeasure X code seed
  let left := preimageRepresentative (rankLowerPoint γ) a
  let right := preimageRepresentative (rankLowerPoint γ) b
  let compares (t : ConstructiblePoint X) := left.value t ∈ right.value t
  have defined : ℒₛₑₜ-predicate compares :=
    DefinableRel.comp (P := Membership.mem) right.value_defined left.value_defined
  let eventSet := event compares defined
  have transitive : IsTransitive D := OpenTuring.SetTheory.Rank.level_transitive γ.succ.succ
  have XPower : X = ℘ W := OpenTuring.SetTheory.Rank.level_succ γ
  have seedIn : seed ∈ X := (derived_seed γ closed coded).2
  have filter : UltrafilterOn X U := (ultrafilter_eval X U).mp (ultrafilter_from_rank_embedding γ closed coded)
  obtain ⟨j, reads, elementary⟩ := coded.decoded_elementary
  let carrier := rankCarrier γ
  let lower := rankLower γ
  obtain ⟨fixed, lowerFixed⟩ := rank_anchors_fixed γ elementary
  have inX (t p : V) : boundedPreimage W t p ∈ X :=
    XPower.symm ▸ mem_power_iff.mpr (fun _ h => (mem_boundedPreimage_at.mp h).1)
  let C := rankSubset γ eventSet.val (event_subset compares defined)
  let A := rankElement γ a.val ha
  let B := rankElement γ b.val hb
  let env : Fin 5 → Domain E D := ![C, carrier, lower, A, B]
  have before : preimageMemEventFormula.eval (domainMem D) env := by
    apply (preimageMemEventFormula_eval transitive env (fun t _ => inX t a.val) (fun t _ => inX t b.val)).mpr
    intro t ht
    let input : ConstructiblePoint X := ⟨t, class_mem (base_in_class X) ht⟩
    have h := (mem_event compares defined input).trans (and_iff_right ht)
    change t ∈ eventSet.val ↔ boundedPreimage W t a.val ∈ boundedPreimage W t b.val
    rw [h]
    change (left.value input).val ∈ (right.value input).val ↔ _
    rw [preimageRepresentative_value _ _ _ ht, preimageRepresentative_value _ _ _ ht]; rfl
  have args : j ∘ env = ![j C, carrier, lower, j A, j B] := by
    funext i
    fin_cases i <;> first | rfl | exact fixed | exact lowerFixed
  have after := (elementary preimageMemEventFormula env).mp before
  rw [args] at after
  have relation := (preimageMemEventFormula_eval transitive _ (fun t _ => inX t (j A).val)
    (fun t _ => inX t (j B).val)).mp after seed seedIn
  change seed ∈ (j C).val ↔ boundedPreimage W seed (j A).val ∈ boundedPreimage W seed (j B).val at relation
  rw [canonical_seed_recovers γ closed coded ha ((reads.at_iff A _).mpr rfl),
    canonical_seed_recovers γ closed coded hb ((reads.at_iff B _).mpr rfl)] at relation
  have measured : eventSet.val ∈ U ↔ seed ∈ (j C).val :=
    event_measured_at_seed γ reads eventSet (event_subset compares defined)
  exact (event_large filter compares defined).symm.trans (measured.trans relation)

/-- A carrier constant agrees modulo the rank measure with the
preimage representative of its image under the rank graph. -/
theorem preimage_modulo_constant (γ : Ordinal V) (closed : OpenTuring.SetTheory.Rank.SuccClosed γ) {code : V}
    (coded : CodedElementary (cumulativeLevel (γ.succ.succ : V)) code)
    [(ConstructiblePoint (cumulativeLevel (γ.succ : V)))↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    (a b : ConstructiblePoint (cumulativeLevel (γ.succ : V)))
    (ha : a.val ∈ cumulativeLevel (γ.succ : V)) (hb : b.val ∈ cumulativeLevel (γ.succ : V))
    (edge : At E code a.val b.val) :
    EqualModulo (derivedMeasure (cumulativeLevel (γ.succ : V)) code (restrictedGraph code (cumulativeLevel (γ : V))))
      (Representative.constant a) (preimageRepresentative (rankLowerPoint γ) b) := by
  let W := cumulativeLevel (γ : V)
  let X := cumulativeLevel (γ.succ : V)
  let D := cumulativeLevel (γ.succ.succ : V)
  let seed := restrictedGraph code W
  let U := derivedMeasure X code seed
  let f := preimageRepresentative (rankLowerPoint γ) b
  let compares (t : ConstructiblePoint X) := a = f.value t
  have defined : ℒₛₑₜ-predicate compares :=
    DefinableRel.comp (P := Eq) (DefinableFunction.const a) f.value_defined
  let eventSet := event compares defined
  have filter : UltrafilterOn X U := (ultrafilter_eval X U).mp (ultrafilter_from_rank_embedding γ closed coded)
  obtain ⟨j, reads, elementary⟩ := coded.decoded_elementary
  obtain ⟨fixed, lowerFixed⟩ := rank_anchors_fixed γ elementary
  let C := rankSubset γ eventSet.val (event_subset compares defined)
  let A := rankElement γ a.val ha
  let B := rankElement γ b.val hb
  let env : Fin 5 → Domain E D := ![C, rankCarrier γ, rankLower γ, B, A]
  have before : preimageConstantEventFormula.eval (domainMem D) env := by
    apply (preimageConstantEventFormula_eval (OpenTuring.SetTheory.Rank.level_transitive γ.succ.succ) env).mpr
    intro t ht
    let input : ConstructiblePoint X := ⟨t, class_mem (base_in_class X) ht⟩
    change t ∈ eventSet.val ↔ a.val = boundedPreimage W t b.val
    rw [(mem_event compares defined input).trans (and_iff_right ht)]
    change a = f.value input ↔ a.val = boundedPreimage W t b.val
    rw [Subtype.ext_iff, preimageRepresentative_value _ _ _ ht]; rfl
  have args : j ∘ env = ![j C, rankCarrier γ, rankLower γ, j B, j A] := by
    funext i
    fin_cases i <;> first | rfl | exact fixed | exact lowerFixed
  have after := (elementary preimageConstantEventFormula env).mp before
  rw [args] at after
  have transferred := (preimageConstantEventFormula_eval (OpenTuring.SetTheory.Rank.level_transitive γ.succ.succ) _).mp after seed
    (derived_seed γ closed coded).2
  change seed ∈ (j C).val ↔ (j A).val = boundedPreimage W seed (j B).val at transferred
  have position : (j A).val = b.val := (reads.at_iff A _).mp edge
  have recovers : boundedPreimage W seed (j B).val = b.val :=
    canonical_seed_recovers γ closed coded hb ((reads.at_iff B _).mpr rfl)
  have seedIn : seed ∈ (j C).val := transferred.mpr (position.trans recovers.symm)
  have measured : eventSet.val ∈ U := (event_measured_at_seed γ reads eventSet (event_subset compares defined)).mpr seedIn
  refine ⟨eventSet.val, measured, fun t ht => ?_⟩
  obtain ⟨inside, proof⟩ := (mem_event compares defined t).mp ht
  change (Representative.constant a).value t = f.value t
  exact (Representative.constant_value a t inside).trans proof

end OpenTuring.Theory.I0.Iteration
