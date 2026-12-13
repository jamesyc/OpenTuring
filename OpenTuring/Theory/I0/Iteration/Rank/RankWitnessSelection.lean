module
public import OpenTuring.SetTheory.Coding.DecodedElementarity
public import OpenTuring.Theory.I0.Iteration.Ultrapower.CarrierRepresentatives
public import OpenTuring.Theory.I0.Iteration.Rank.StageRestriction
public import OpenTuring.SetTheory.Rank.CodedEmbedding
public import OpenTuring.SetTheory.Rank.WitnessLogic
public import OpenTuring.Theory.I0.Iteration.Ultrapower.UltrapowerLogic

public section

open OpenTuring.SetTheory.Classes (base_in_class class_mem)

open OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Classes (ConstructiblePoint)

namespace OpenTuring.Theory.I0.Iteration

open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Coding.AssignmentCode (At Domain)
open OpenTuring.SetTheory.Coding.SetAssignments (CodedElementary restrictedGraph)
open OpenTuring.SetTheory.Coding.SetElementarity (domainMem)
open OpenTuring.SetTheory.Rank (cumulativeLevel)
open OpenTuring.SetTheory.RankStage OpenTuring.SetTheory.RelativeHierarchy OpenTuring.SetTheory.RelativeSetOperations

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

local notation "E" => (fun (x y : V) => x ∈ y)
local notation "Point" => Domain E

/-- The rank-derived measure selects constructible witnesses for
relations on its carrier. Pulling a parameter back along each input's
graph gives the witness function, using the canonical seed at the image. -/
theorem rank_preimage_on_large (γ : Ordinal V) (limit : OpenTuring.SetTheory.Rank.SuccClosed γ) {code : V}
    (coded : CodedElementary (cumulativeLevel (γ.succ.succ : V)) code)
    (moved : ∃ x ∈ cumulativeLevel (γ.succ.succ : V), ¬At E code x x)
    [(ConstructiblePoint (cumulativeLevel (γ.succ : V)))↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    (R : ConstructiblePoint (cumulativeLevel (γ.succ : V))) :
    let X := cumulativeLevel (γ.succ : V)
    let U := derivedMeasure X code (restrictedGraph code (cumulativeLevel (γ : V)))
    Large U (fun t : ConstructiblePoint X => ∃ y : ConstructiblePoint X, y.val ∈ X ∧ (⟨t, y⟩ₖ : ConstructiblePoint X) ∈ R) →
    ∃ b : ConstructiblePoint X, b.val ∈ X ∧ Large U (fun t =>
      (⟨t, (preimageRepresentative (rankLowerPoint γ) b).value t⟩ₖ : ConstructiblePoint X) ∈ R) := by
  let W := cumulativeLevel (γ : V)
  let X := cumulativeLevel (γ.succ : V)
  let D := cumulativeLevel (γ.succ.succ : V)
  let seed := restrictedGraph code W
  let U := derivedMeasure X code seed
  dsimp only
  intro large
  obtain ⟨A, measured, step⟩ := large
  obtain ⟨subA, _, imageA, atA, containsSeed⟩ := (mem_derivedMeasure X code seed A).mp measured
  have subNat : (ω : V) ⊆ W := subset_trans (RankStatement.embedding_height_infinite γ coded moved) (OpenTuring.SetTheory.Rank.ordinal_subset_level γ)
  have zeroW : (0 : V) ∈ W := subNat _ zero_mem_ω
  have oneW : (1 : V) ∈ W := subNat _ (ofNat_mem_ω 1)
  have seedX : seed ∈ X := (derived_seed γ limit coded).2
  have powD : D = ℘ X := OpenTuring.SetTheory.Rank.level_succ γ.succ
  have powX : X = ℘ W := OpenTuring.SetTheory.Rank.level_succ γ
  have transitive : IsTransitive D := OpenTuring.SetTheory.Rank.level_transitive γ.succ.succ
  obtain ⟨j, reads, elementary⟩ := coded.decoded_elementary
  let subsetPoint (B : V) (inside : B ⊆ X) : Point D := ⟨B, powD.symm ▸ mem_power_iff.mpr inside⟩
  let carrier := subsetPoint X (subset_refl X)
  let pt (t : V) (inside : t ∈ X) : Point D := ⟨t, transitive.transitive _ carrier.property t inside⟩
  have fixX : j carrier = carrier := RankStatement.largest_fixed transitive elementary carrier fun B h =>
    mem_power_iff.mp (powD ▸ h)
  let lower := pt W (powX.symm ▸ self_mem_power W)
  have union : W = ⋃ˢ X := by rw [powX, union_power]
  have fixW : j lower = lower := by
    have image := preserves_union transitive elementary (out := lower) (A := carrier) union
    rw [fixX] at image
    exact Subtype.ext (image.trans union.symm)
  have lowIn : W ⊆ X := by
    intro t ht
    rw [powX, mem_power_iff]
    exact (OpenTuring.SetTheory.Rank.level_transitive γ).transitive t ht
  let zero := pt 0 (lowIn _ zeroW)
  let one := pt 1 (lowIn _ oneW)
  have fixedNat (n : V) (hn : n ∈ (ω : V)) (inside : n ∈ X) : j (pt n inside) = pt n inside :=
    Subtype.ext ((reads.at_iff (pt n inside) n).mp (fixes_natural_ordinals transitive coded n hn (pt n inside).property))
  have fixZero : j zero = zero := fixedNat 0 zero_mem_ω (lowIn _ zeroW)
  have fixOne : j one = one := fixedNat 1 (ofNat_mem_ω 1) (lowIn _ oneW)
  have tagsIn (t : V) (ht : t ∈ X) (y : V) (hy : y ∈ X) : taggedPair (0 : V) 1 t y ∈ X :=
    taggedPair_rank γ limit zeroW oneW ht hy
  have tagsKnown (t : V) (ht : t ∈ X) (y : V) (hy : y ∈ X) : taggedPair (0 : V) 1 t y ∈ D :=
    (pt _ (tagsIn t ht y hy)).property
  let relation := encodedRelation X 0 1 R.val
  let relPoint := subsetPoint relation (encodedRelation_subset X 0 1 R.val)
  let support := subsetPoint A subA
  let args : Fin 5 → Point D := ![support, relPoint, carrier, zero, one]
  have before : rankWitnessFormula.eval (domainMem D) args := by
    apply (rankWitnessFormula_eval transitive args (fun t ht y hy => tagsKnown t (subA t ht) y hy)).mpr
    intro t ht
    let input : ConstructiblePoint X := ⟨t, class_mem (base_in_class X) (subA t ht)⟩
    obtain ⟨y, hy, edge⟩ := step input ht
    exact ⟨y.val, hy, (encodedRelation_reads SetTheory.zero_ne_one (tagsIn t (subA t ht) y.val hy)).mpr
      ((class_entry_iff R input y).mp edge)⟩
  have values : j ∘ args = ![j support, j relPoint, carrier, zero, one] := by
    funext i
    fin_cases i
    · rfl
    · rfl
    · exact fixX
    · exact fixZero
    · exact fixOne
  have after := (elementary rankWitnessFormula args).mp before
  rw [values] at after
  have subImage : (j support).val ⊆ X := mem_power_iff.mp (powD ▸ (j support).property)
  -- Fix the assignment before elaborating the tagged-set side conditions.
  obtain ⟨b, hb, selected⟩ := (rankWitnessFormula_eval transitive
    ![j support, j relPoint, carrier, zero, one]
    (fun t ht y hy => tagsKnown t (subImage t ht) y hy)).mp after seed
      (((reads.at_iff support imageA).mp atA).symm ▸ containsSeed)
  let w := rankLowerPoint γ
  let bClass : ConstructiblePoint X := ⟨b, class_mem (base_in_class X) hb⟩
  let pick (t : ConstructiblePoint X) := boundedPreimage w t bClass
  have pickDef : ℒₛₑₜ-function₁ pick := preimage_definable w bClass
  let P (t : ConstructiblePoint X) := (⟨t, pick t⟩ₖ : ConstructiblePoint X) ∈ R
  have defined : ℒₛₑₜ-predicate P := by
    have pair : (ℒₛₑₜ).DefinableFunction
        (fun v : Fin 1 → ConstructiblePoint X => (⟨v 0, pick (v 0)⟩ₖ : ConstructiblePoint X)) :=
      DefinableFunction₂.comp (DefinableFunction.projection 0) pickDef
    exact DefinableRel.comp (P := Membership.mem) (DefinableFunction.const R) pair
  let C := event P defined
  let eventPoint := subsetPoint C.val (event_subset P defined)
  let bPoint := pt b hb
  let eventArgs : Fin 7 → Point D := ![eventPoint, relPoint, carrier, lower, bPoint, zero, one]
  have pickX (t b : V) : boundedPreimage W t b ∈ X :=
    powX.symm ▸ mem_power_iff.mpr (fun _ h => (mem_boundedPreimage_at.mp h).1)
  have beforeEvent : preimageEventFormula.eval (domainMem D) eventArgs := by
    apply (preimageEventFormula_eval transitive eventArgs (fun t _ => pickX t b)
      (fun t ht => tagsKnown t ht _ (pickX t b))).mpr
    intro t ht
    let input : ConstructiblePoint X := ⟨t, class_mem (base_in_class X) ht⟩
    have read := (mem_event P defined input).trans (and_iff_right ht)
    change t ∈ C.val ↔ taggedPair 0 1 t (boundedPreimage W t b) ∈ relation
    have target := encodedRelation_reads (R := R.val) SetTheory.zero_ne_one (tagsIn t ht _ (pickX t b))
    exact read.trans ((class_entry_iff R input (pick input)).trans
      (by simpa only [pick, class_preimage_val, w, input, bClass, rankLowerPoint, W] using target.symm))
  have imageEventArgs : j ∘ eventArgs = ![j eventPoint, j relPoint, carrier, lower, j bPoint, zero, one] := by
    funext i
    fin_cases i
    · rfl
    · rfl
    · exact fixX
    · exact fixW
    · rfl
    · exact fixZero
    · exact fixOne
  have afterEvent := (elementary preimageEventFormula eventArgs).mp beforeEvent
  rw [imageEventArgs] at afterEvent
  have recovers : boundedPreimage W seed (j bPoint).val = b :=
    canonical_seed_recovers γ limit coded hb ((reads.at_iff bPoint _).mpr rfl)
  have hit : seed ∈ (j eventPoint).val :=
    ((preimageEventFormula_eval transitive
      ![j eventPoint, j relPoint, carrier, lower, j bPoint, zero, one]
      (fun t _ => pickX t (j bPoint).val)
      (fun t ht => tagsKnown t ht _ (pickX t (j bPoint).val))).mp afterEvent seed seedX).mpr
      (recovers.symm ▸ selected)
  have inU : C.val ∈ U := (mem_derivedMeasure _ _ _ _).mpr
    ⟨event_subset P defined, C.property, (j eventPoint).val, (reads.at_iff eventPoint _).mpr rfl, hit⟩
  refine ⟨bClass, hb, C.val, inU, fun t ht => ?_⟩
  obtain ⟨inX, accepts⟩ := (mem_event P defined t).mp ht
  rw [preimageRepresentative_point w bClass t inX]
  exact accepts

theorem rank_witness_on_large (γ : Ordinal V) (limit : OpenTuring.SetTheory.Rank.SuccClosed γ) {code : V}
    (coded : CodedElementary (cumulativeLevel (γ.succ.succ : V)) code)
    (moved : ∃ x ∈ cumulativeLevel (γ.succ.succ : V), ¬At E code x x)
    [(ConstructiblePoint (cumulativeLevel (γ.succ : V)))↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    (R : ConstructiblePoint (cumulativeLevel (γ.succ : V))) :
    let X := cumulativeLevel (γ.succ : V)
    let U := derivedMeasure X code (restrictedGraph code (cumulativeLevel (γ : V)))
    Large U (fun t : ConstructiblePoint X => ∃ y : ConstructiblePoint X, y.val ∈ X ∧ (⟨t, y⟩ₖ : ConstructiblePoint X) ∈ R) →
    ∃ f : Representative X, Large U (fun t => (⟨t, f.value t⟩ₖ : ConstructiblePoint X) ∈ R) := by
  dsimp only
  intro large
  obtain ⟨b, _, selected⟩ := rank_preimage_on_large γ limit coded moved R large
  exact ⟨preimageRepresentative (rankLowerPoint γ) b, selected⟩

end OpenTuring.Theory.I0.Iteration
