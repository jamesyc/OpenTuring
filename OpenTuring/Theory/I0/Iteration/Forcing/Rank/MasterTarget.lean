module
public import OpenTuring.Theory.I0.Iteration.Forcing.Rank.CheckedMasterCode
public import OpenTuring.Theory.I0.Iteration.Forcing.Rank.FullPowerAgreement
public import OpenTuring.Theory.I0.Iteration.Forcing.Rank.SecondStage

public section


open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory
open OpenTuring.FirstOrder
open scoped OpenTuring.FirstOrder.DirectTranslation
open OpenTuring.SetTheory.Classes (ConstructiblePoint basePoint class_zf)

namespace OpenTuring.SetTheory.Forcing
open OpenTuring.Theory.I0.Iteration
open OpenTuring.SetTheory (MembershipEndEmbedding)
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Coding.AssignmentCode (At)
open OpenTuring.FirstOrder.MembershipFragment (Elementary)
open OpenTuring.SetTheory.Rank (cumulativeLevel)
open OpenTuring.SetTheory.RelativeHierarchy OpenTuring.SetTheory.OrdinalChoice
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] [Countable V]
variable {Y k : V} (d : DiagonalGround Y k)
local notation "A" => ConstructiblePoint Y
local notation "B" => ExtendedPoint Y k

/-- Select an outer generic through the master; its restriction is the
filter used by the smaller elementary lift. Rank agreement and the
checked ground graph then give the strengthened rank sentence in the
larger extension, where the second-stage arithmetic transfer applies. -/
theorem DiagonalGround.target_from_master :
    letI := class_zf Y
    letI := class_zf (extensionBase Y k)
    let e := d.inclusion
    let C := basePoint Y
    ∀ (j : A → A) (elem : Elementary (· ∈ ·) j) (h : Ordinal A),
      (∀ x ∈ ℘ C, At (fun a b : V => a ∈ b) k x.val (j x).val) →
      OpenTuring.SetTheory.Rank.SuccClosed h → Ordinal.ω < h → C = cumulativeLevel h.succ.val →
      j h.val = h.val → (∀ n ∈ (ω : A), j n = n) → (∃ x ∈ h.val, j x ≠ x) →
      ∀ {P o one : A}, P ⊆ C → j P = P → j o = o → j one = one →
      ∀ law : Iteration.OrderLaws P o one,
        (∃ r ∈ P, ∀ G : GroundGeneric P (Refines o), G.holds r → ∀ p, G.holds p → G.holds (j p)) →
        (∀ G : GroundGeneric P (Refines o),
          letI := generic_extension_zf law.2.1 G law.1 law.2.2.1 law.2.2.2
          let p := checkEmbedding law.2.1 G law.1 law.2.2.1 law.2.2.2
          let δ := (p.map_ordinal h.val h.ordinal).toOrdinal
          HistoryChoice δ.val ∧ ∃ T ⊆ C, ∃ E ∈ cumulativeLevel δ.succ.val ^ p.toEmbedding T, range E = cumulativeLevel δ.succ.val) →
        ∃ (M : Type) (_ : Nonempty M) (structureM : SetStructure M), letI := structureM
          M↓[ℒₛₑₜ] ⊧* OpenTuring.Theory.I0.zfcI0 ∧ ∀ φ : ArithmeticSentence,
            B↓[ℒₛₑₜ] ⊧ OpenTuring.OmegaInterpretation.arithmeticTranslation.translate φ ↔
            M↓[ℒₛₑₜ] ⊧ OpenTuring.OmegaInterpretation.arithmeticTranslation.translate φ := by
  letI := class_zf Y
  letI := class_zf (extensionBase Y k)
  let e := d.inclusion
  let f := e.toEmbedding
  let C := basePoint Y
  dsimp only
  intro j elementary h acts closed nat rank fixedH fixes moved P o one small fixP fixO fixOne law master models
  obtain ⟨r,hr,preserve⟩ := master
  let big := e.map_order_laws law
  obtain ⟨H,on⟩ := ground_generic_exists ((e.mem_iff _ _).mpr hr) big.1 big.2.1
  let G := e.restrictGeneric H
  have gr : G.holds r := (e.restrictGeneric_holds H r).mpr on
  let X := GenericExtension law.2.1 G law.1
  let Z := GenericExtension big.2.1 H big.1
  letI := generic_extension_zf law.2.1 G law.1 law.2.2.1 law.2.2.2
  letI := generic_extension_zf big.2.1 H big.1 big.2.2.1 big.2.2.2
  letI : Countable Z := (genericNameModel big.2.1 H big.1).onto.countable
  let p := checkEmbedding law.2.1 G law.1 law.2.2.1 law.2.2.2
  let q := checkEmbedding big.2.1 H big.1 big.2.2.1 big.2.2.2
  let δ := (p.map_ordinal h.val h.ordinal).toOrdinal
  let δ' := (q.map_ordinal (f h.val) (e.map_ordinal h.val h.ordinal)).toOrdinal
  obtain ⟨long,T,sub,E,fn,onto⟩ := models G
  have presentation : ∃ g ∈ (℘ (cumulativeLevel δ.val)) ^ p.toEmbedding T, range g = ℘ (cumulativeLevel δ.val) := by
    rw [← OpenTuring.SetTheory.Rank.level_succ δ]
    exact ⟨E,fn,onto⟩
  obtain ⟨L,_,checks,ranks,outerDC⟩ := d.full_power_agreement h closed nat rank small sub law H presentation long
  obtain ⟨code,action⟩ := d.checked_master_code j acts law H L checks
  obtain ⟨m,pair,rangeM⟩ := d.presentation.square
  obtain ⟨filter,seen⟩ := generic_filter_set law.2.1 G law.1 one
  let η := (L.map_ordinal δ.val δ.ordinal).toOrdinal
  have eq : η = δ' := Ordinal.ext (checks h.val)
  have levels : L.toEmbedding (℘ (cumulativeLevel δ.succ.val)) = cumulativeLevel η.succ.succ.val := by
    rw [eq,OpenTuring.SetTheory.Rank.level_succ δ]
    exact ranks
  have strong := strengthened_of_master_power_presentation law G small sub pair rangeM elementary fixP fixO fixOne
    (preserve G gr) h fixedH fixes moved L E filter seen fn onto levels ((congrArg (fun θ : Ordinal Z => HistoryChoice θ.val) eq).mpr outerDC) code action
  obtain ⟨M,ne,sm,target,pres⟩ := target_of_strengthened_rank (V := Z) strong
  exact ⟨M,ne,sm,target,fun φ => (check_arithmetic_iff big.2.1 H big.1 big.2.2.1 big.2.2.2 φ).trans (pres φ)⟩

end OpenTuring.SetTheory.Forcing
