module
public import OpenTuring.Theory.I0.Iteration.Forcing.Rank.CheckedPower
public import OpenTuring.Theory.I0.Iteration.Forcing.Rank.PrefixChoice
public import OpenTuring.Theory.I0.Iteration.Forcing.Rank.TailRankAgreement

public section


open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Graphs

open OpenTuring.SetTheory.Classes (ConstructiblePoint basePoint class_zf)

namespace OpenTuring.SetTheory.Forcing
open OpenTuring.Theory.I0.Iteration
open OpenTuring.SetTheory (MembershipEndEmbedding)
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Rank (cumulativeLevel)
open OpenTuring.SetTheory.RankStage OpenTuring.SetTheory.RelativeHierarchy OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.OrdinalChoice
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {Y k : V} (d : DiagonalGround Y k)
local notation "A" => ConstructiblePoint Y
local notation "B" => ExtendedPoint Y k

/-- A presentation of the small model's successor rank by checked
carrier indices suffices to identify the double successor rank in the
outer model. The outer generic can be any generic on the common order. -/
theorem DiagonalGround.full_power_agreement :
    letI := class_zf Y
    letI := class_zf (extensionBase Y k)
    let e := d.inclusion
    let f := e.toEmbedding
    ∀ (h : Ordinal A), OpenTuring.SetTheory.Rank.SuccClosed h → Ordinal.ω < h → basePoint Y = cumulativeLevel h.succ.val →
      ∀ {P o one T : A}, P ⊆ basePoint Y → T ⊆ basePoint Y →
      ∀ (law : Iteration.OrderLaws P o one) (H : GroundGeneric (f P) (Refines (f o))),
        let G := e.restrictGeneric H
        let big := e.map_order_laws law
        letI := generic_extension_zf law.2.1 G law.1 law.2.2.1 law.2.2.2
        letI := generic_extension_zf big.2.1 H big.1 big.2.2.1 big.2.2.2
        let p := checkEmbedding law.2.1 G law.1 law.2.2.1 law.2.2.2
        let q := checkEmbedding big.2.1 H big.1 big.2.2.1 big.2.2.2
        let δ := (p.map_ordinal h.val h.ordinal).toOrdinal
        let δ' := (q.map_ordinal (f h.val) (e.map_ordinal _ h.ordinal)).toOrdinal
        (∃ chart ∈ (℘ (cumulativeLevel δ.val)) ^ p.toEmbedding T, range chart = ℘ (cumulativeLevel δ.val)) →
        HistoryChoice δ.val →
        ∃ L : MembershipEndEmbedding (GenericExtension law.2.1 G law.1) (GenericExtension big.2.1 H big.1),
          (∀ a : A, L.toEmbedding ((genericNameModel law.2.1 G law.1).val a) = (genericNameModel big.2.1 H big.1).val (f a)) ∧
          (∀ a : A, L.toEmbedding (p.toEmbedding a) = q.toEmbedding (f a)) ∧
          L.toEmbedding (℘ (℘ (cumulativeLevel δ.val))) = cumulativeLevel δ'.succ.succ.val ∧ HistoryChoice δ'.val := by
  letI := class_zf Y
  letI := class_zf (extensionBase Y k)
  let e := d.inclusion
  let f := e.toEmbedding
  dsimp only
  intro h closed high rank P o one T small indices law H
  let C := basePoint Y
  let G := e.restrictGeneric H
  let big := e.map_order_laws law
  letI := generic_extension_zf law.2.1 G law.1 law.2.2.1 law.2.2.2
  letI := generic_extension_zf big.2.1 H big.1 big.2.2.1 big.2.2.2
  let p := checkEmbedding law.2.1 G law.1 law.2.2.1 law.2.2.2
  let q := checkEmbedding big.2.1 H big.1 big.2.2.1 big.2.2.2
  let h' := (e.map_ordinal h.val h.ordinal).toOrdinal
  let δ := (p.map_ordinal h.val h.ordinal).toOrdinal
  let δ' := (q.map_ordinal h'.val h'.ordinal).toOrdinal
  let U := cumulativeLevel δ.val
  let U' := cumulativeLevel δ'.val
  intro presentation long
  obtain ⟨chart,fn,onto⟩ := presentation
  obtain ⟨L,values,checks,agree⟩ := d.generic_checked_subsets small law H
  have covered (z : GenericExtension big.2.1 H big.1) (sub : z ⊆ L.toEmbedding (p.toEmbedding T)) :=
    agree z (subset_trans sub ((checks C) ▸ L.map_subset (p.map_subset indices)))
  have power := L.subset_agreement_image fn onto covered
  have atSucc : ∀ z ⊆ L.toEmbedding (cumulativeLevel δ.succ.val), ∃ x, L.toEmbedding x = z := by
    simpa only [OpenTuring.SetTheory.Rank.level_succ δ] using power
  have heightEq : L.toEmbedding δ.val = δ'.val := checks h.val
  have sEq : L.toEmbedding δ.succ.val = δ'.succ.val := (L.map_succ δ.val).trans (congrArg succ heightEq)
  have highEq : L.toEmbedding δ.succ.succ.val = δ'.succ.succ.val := (L.map_succ δ.succ.val).trans (congrArg succ sEq)
  have ranks := L.rank_eq_of_subsets δ.succ atSucc
  have low : L.toEmbedding U = U' := (ranks δ (δ.lt_succ.le.trans δ.succ.lt_succ.le)).trans (congrArg cumulativeLevel heightEq)
  have middle : L.toEmbedding (℘ U) = ℘ U' := by
    simpa only [OpenTuring.SetTheory.Rank.level_succ] using (ranks δ.succ δ.succ.lt_succ.le).trans (congrArg cumulativeLevel sEq)
  have last : L.toEmbedding (℘ (℘ U)) = cumulativeLevel δ'.succ.succ.val := by
    exact (congrArg L.toEmbedding ((congrArg (fun x => ℘ x) (OpenTuring.SetTheory.Rank.level_succ δ).symm).trans (OpenTuring.SetTheory.Rank.level_succ δ.succ).symm)).trans
      ((ranks δ.succ.succ le_rfl).trans (congrArg cumulativeLevel highEq))
  have topLevel : f C = cumulativeLevel h'.succ.val := by
    have cap : cumulativeLevel h.succ.val ⊆ C := fun x hx => (congrArg (fun a : A => x ∈ a) rank).mpr hx
    exact (congrArg f rank).trans ((d.level_eq h.succ cap).trans (congrArg cumulativeLevel (e.map_succ h.val)))
  have cl := map_closed p h closed
  have cl' := map_closed q h' (map_closed e h closed)
  have natBelow : (ω : GenericExtension law.2.1 G law.1) ∈ δ.val := p.map_omega ▸ (p.mem_iff _ _).mpr high
  obtain ⟨sq,typed,surj⟩ := power_rank_square δ cl
    (subset_trans (δ.ordinal.toIsTransitive.transitive _ natBelow) (OpenTuring.SetTheory.Rank.ordinal_subset_level δ))
  have dc := L.carrier_history_choice_of_agreement δ δ δ' δ' heightEq cl cl' (OpenTuring.SetTheory.Rank.ordinal_subset_level δ)
    low middle power typed surj (long (℘ U))
  exact ⟨L,values,checks,last,d.generic_choice_of_carrier h' topLevel big H δ' dc⟩

end OpenTuring.SetTheory.Forcing
