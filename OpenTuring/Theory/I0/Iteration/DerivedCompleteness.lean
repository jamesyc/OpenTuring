module
public import OpenTuring.SetTheory.Coding.DecodedElementarity
public import OpenTuring.Theory.I0.Iteration.FixedOmega
public import OpenTuring.Theory.I0.Iteration.Rank.StageRestriction
public import OpenTuring.SetTheory.Rank.CodedEmbedding
public import OpenTuring.SetTheory.Rank.TaggingLogic
public import OpenTuring.Theory.I0.Iteration.Ultrapower.UltrapowerWellFounded

public section


open OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory OpenTuring.SetTheory.Choice
open OpenTuring.SetTheory.Classes (ConstructiblePoint)

namespace OpenTuring.Theory.I0.Iteration

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Coding.AssignmentCode (Domain)
open OpenTuring.SetTheory.Coding.SetAssignments (CodedElementary)
open OpenTuring.SetTheory.Coding.SetElementarity (domainMem)
open OpenTuring.SetTheory.Rank (cumulativeLevel cumulativeLevel_mono)
open OpenTuring.SetTheory.RankStage OpenTuring.SetTheory.RelativeHierarchy

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

local notation "Point" => Domain (fun (x y : V) => x ∈ y)

/-- Countable completeness of the derived measure at a limit rank.
Encode the entire sequence of measured subsets as a single subset of
the carrier, so the elementary map can act on it at the same rank. -/
theorem derived_countably_complete (γ : Ordinal V) (limit : ∀ β < γ, β.succ < γ)
    (naturals : (ω : V) ⊆ cumulativeLevel (γ : V)) {code seed : V}
    (coded : CodedElementary (cumulativeLevel (γ.succ.succ : V)) code)
    (seedIn : seed ∈ cumulativeLevel (γ.succ : V)) :
    InternallyCountablyComplete (derivedMeasure (cumulativeLevel (γ.succ : V)) code seed) := by
  let W := cumulativeLevel (γ : V)
  let X := cumulativeLevel (γ.succ : V)
  let D := cumulativeLevel (γ.succ.succ : V)
  let U := derivedMeasure X code seed
  intro family function
  letI : IsFunction family := IsFunction.of_mem function
  have powD : D = ℘ X := OpenTuring.SetTheory.Rank.level_succ γ.succ
  have powX : X = ℘ W := OpenTuring.SetTheory.Rank.level_succ γ
  have transitive : IsTransitive D := OpenTuring.SetTheory.Rank.level_transitive γ.succ.succ
  obtain ⟨j, decoded, elementary⟩ := coded.decoded_elementary
  let asSubset (A : V) (sub : A ⊆ X) : Point D :=
    ⟨A, (congrArg (fun R : V => A ∈ R) powD).mpr (mem_power_iff.mpr sub)⟩
  let carrier := asSubset X (subset_refl X)
  have fixesCarrier : j carrier = carrier := RankStatement.largest_fixed transitive elementary carrier fun A inD =>
    mem_power_iff.mp (powD ▸ inD)
  have wInD : W ⊆ D := cumulativeLevel_mono (le_trans (le_of_lt γ.lt_succ) (le_of_lt γ.succ.lt_succ))
  have omegaX : (ω : V) ∈ X := powX.symm ▸ mem_power_iff.mpr naturals
  have omegaIn : (ω : V) ∈ D := transitive.transitive X carrier.property _ omegaX
  let omega : Point D := ⟨ω, omegaIn⟩
  have fixesOmega : j omega = omega := elementary_fixes_omega transitive omegaIn elementary
  let index (i : V) (hi : i ∈ (ω : V)) : Point D := ⟨i, wInD i (naturals i hi)⟩
  have fixesIndex (i : V) (hi : i ∈ (ω : V)) : j (index i hi) = index i hi := by
    apply Subtype.ext
    exact (decoded.at_iff (index i hi) i).mp
      (fixes_natural_ordinals transitive coded i hi (index i hi).property)
  let zero := index 0 zero_mem_ω
  let one := index 1 (ofNat_mem_ω 1)
  have fixesZero : j zero = zero := fixesIndex 0 zero_mem_ω
  have fixesOne : j one = one := fixesIndex 1 (ofNat_mem_ω 1)
  have inX (i : V) (hi : i ∈ (ω : V)) (t : V) (ht : t ∈ X) : tagged (0 : V) 1 i t ∈ X :=
    tagged_rank γ limit (naturals 0 zero_mem_ω) (naturals 1 (ofNat_mem_ω 1)) (naturals i hi) ht
  have inD (i : V) (hi : i ∈ (ω : V)) (t : V) (ht : t ∈ X) : tagged (0 : V) 1 i t ∈ D :=
    transitive.transitive X carrier.property _ (inX i hi t ht)
  let B := taggedFamily X family
  have subB : B ⊆ X := taggedFamily_subset X family
  let familyPoint := asSubset B subB
  have after (i : V) (hi : i ∈ (ω : V)) : tagged (0 : V) 1 i seed ∈ (j familyPoint).val := by
    obtain ⟨A, measured, atA⟩ := exists_of_mem_function function i hi
    obtain ⟨subA, _, y, atY, hits⟩ := (mem_derivedMeasure X code seed A).mp measured
    let sectionPoint := asSubset A subA
    let idx := index i hi
    let args : Fin 6 → Point D := ![idx, sectionPoint, familyPoint, carrier, zero, one]
    have domain (t : V) (ht : t ∈ (args 3).val) : tagged (args 4).val (args 5).val (args 0).val t ∈ D :=
      inD i hi t ht
    have prior := (sectionFormula_eval transitive args domain).mpr fun t ht =>
      (taggedFamily_reads (IsFunction.of_mem function) hi atA (inX i hi t ht)).symm
    have values : j ∘ args = ![idx, j sectionPoint, j familyPoint, carrier, zero, one] := by
      funext k
      fin_cases k <;> first | rfl | exact fixesIndex i hi | exact fixesCarrier | exact fixesZero | exact fixesOne
    have read := (elementary sectionFormula args).mp prior
    rw [values] at read
    have holds := (sectionFormula_eval transitive _ (inD i hi)).mp read
    have seedImage : seed ∈ (j sectionPoint).val :=
      ((decoded.at_iff sectionPoint y).mp atY).symm ▸ hits
    exact (holds seed seedIn).mp seedImage
  let args : Fin 5 → Point D := ![familyPoint, omega, carrier, zero, one]
  have values : j ∘ args = ![j familyPoint, omega, carrier, zero, one] := by
    funext k
    fin_cases k <;> first | rfl | exact fixesOmega | exact fixesCarrier | exact fixesZero | exact fixesOne
  have image : intersectionFormula.eval (domainMem D) ![j familyPoint, omega, carrier, zero, one] :=
    (intersectionFormula_eval transitive ![j familyPoint, omega, carrier, zero, one] inD).mpr ⟨seed, seedIn, after⟩
  have initial := (elementary intersectionFormula args).mpr (values.symm ▸ image)
  obtain ⟨t, ht, all⟩ := (intersectionFormula_eval transitive args inD).mp initial
  exact ⟨t, fun i hi A entry => (taggedFamily_reads (IsFunction.of_mem function) hi entry (inX i hi t ht)).mp (all i hi)⟩

/-- With dependent choice in the ambient model, the rank-derived
ultrapower has local values at each of its constructible functions. -/
theorem derived_local_values (γ : Ordinal V) (limit : ∀ β < γ, β.succ < γ)
    (naturals : (ω : V) ⊆ cumulativeLevel (γ : V)) {code seed : V}
    (coded : CodedElementary (cumulativeLevel (γ.succ.succ : V)) code)
    (seedIn : seed ∈ cumulativeLevel (γ.succ : V))
    [(ConstructiblePoint (cumulativeLevel (γ.succ : V)))↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    (dc : OpenTuring.SetTheory.Choice.PointedDC V)
    (witnesses : ExistentialWitnesses (X := cumulativeLevel (γ.succ : V))
      (derivedMeasure (cumulativeLevel (γ.succ : V)) code seed)) (a : V)
    (eligible : Admissible (cumulativeLevel (γ.succ : V)) a) :
    ∃ y, ValueAt (cumulativeLevel (γ.succ : V)) (derivedMeasure (cumulativeLevel (γ.succ : V)) code seed) a y :=
  local_values_of_countably_complete ((ultrafilter_eval _ _).mp (derived_ultrafilter γ coded seedIn))
    witnesses dc (derived_countably_complete γ limit naturals coded seedIn) a eligible

end OpenTuring.Theory.I0.Iteration
