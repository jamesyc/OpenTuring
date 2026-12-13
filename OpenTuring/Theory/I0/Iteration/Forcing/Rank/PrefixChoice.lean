module
public import OpenTuring.Theory.I0.Iteration.Choice.ChoiceForcingGlobalRankLift
public import OpenTuring.Theory.I0.Iteration.Choice.ChoiceForcingWidthRegularBounds
public import OpenTuring.Theory.I0.Iteration.Forcing.Rank.CarrierAgreement
public import OpenTuring.Theory.I0.Iteration.Forcing.Rank.CheckedCarrier

public section


open OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Classes (TransitiveClass)
open OpenTuring.SetTheory.Graphs

open OpenTuring.SetTheory.Classes (ConstructiblePoint basePoint class_zf)

namespace OpenTuring.SetTheory.Forcing
open OpenTuring.Theory.I0.Iteration
open OpenTuring.SetTheory (MembershipEndEmbedding)
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Rank (cumulativeLevel)

open OpenTuring.SetTheory.RelativeHierarchy OpenTuring.SetTheory.RankStage OpenTuring.SetTheory.Graphs OpenTuring.Theory.I0.Iteration OpenTuring.SetTheory.OrdinalChoice
variable {V W : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable [SetStructure W] [Nonempty W] [W↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem map_closed (e : MembershipEndEmbedding V W) (h : Ordinal V) (closed : OpenTuring.SetTheory.Rank.SuccClosed h) :
    OpenTuring.SetTheory.Rank.SuccClosed (e.map_ordinal h.val h.ordinal).toOrdinal := by
  intro a ha
  obtain ⟨b,hb,eq⟩ := (e.mem_image_iff a.val h.val).mp ha
  have hit := (e.mem_iff (succ b) h.val).mpr (closed (h.ordinal.of_mem hb).toOrdinal hb)
  exact (congrArg (fun t : W => succ t ∈ e.toEmbedding h.val) eq).mpr (e.map_succ b ▸ hit)

/-- A surjection onto pairs in a transitive class is still surjective in the ambient model. -/
private theorem ambient_square {P : V → Prop} [TransitiveClass P] [Nonempty (Subtype P)]
    [(Subtype P)↓[ℒₛₑₜ] ⊧* 𝗭𝗙] (C : Subtype P)
    (square : ∃ q ∈ (C ×ˢ C) ^ C, range q = C ×ˢ C) :
    ∃ q ∈ (C.val ×ˢ C.val) ^ C.val, range q = C.val ×ˢ C.val := by
  obtain ⟨q, fn, onto⟩ := square
  have target : (C ×ˢ C).val = C.val ×ˢ C.val := class_product_val C C
  refine ⟨q.val, target ▸ (class_function_iff q C (C ×ˢ C)).mp fn, ?_⟩
  exact (class_range_val q).symm.trans ((congrArg (fun z : Subtype P => z.val) onto).trans target)

attribute [local irreducible] OpenTuring.SetTheory.Classes.RelativeConstructible
  cumulativeLevel extensionBase

theorem power_rank_square (h : Ordinal V) (closed : OpenTuring.SetTheory.Rank.SuccClosed h) (nat : (ω : V) ⊆ cumulativeLevel h.val) :
    let C := ℘ (cumulativeLevel h.val)
    ∃ q ∈ (C ×ˢ C) ^ C, range q = C ×ˢ C := by
  let Y := ℘ (cumulativeLevel h.val)
  letI := class_zf Y
  let C := basePoint Y
  exact ambient_square (P := OpenTuring.SetTheory.Classes.RelativeConstructible Y) C
    (class_carrier_square (X := Y) C h closed nat (OpenTuring.SetTheory.Rank.level_succ h).symm)

private theorem maps_level_of_agreement {P Q : V → Prop} [TransitiveClass P] [TransitiveClass Q]
    [Nonempty (Subtype P)] [Nonempty (Subtype Q)]
    [(Subtype P)↓[ℒₛₑₜ] ⊧* 𝗭𝗙] [(Subtype Q)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    (oldOrd : ∀ a : Ordinal V, P a.val) (newOrd : ∀ a : Ordinal V, Q a.val)
    (e : MembershipEndEmbedding (Subtype P) (Subtype Q))
    (reads : ∀ a, (e.toEmbedding a).val = a.val)
    (a : Ordinal (Subtype P)) (agreement : ∀ x ⊆ (cumulativeLevel a.val).val, P x ↔ Q x) :
    e.toEmbedding (cumulativeLevel a.val) = cumulativeLevel (e.toEmbedding a.val) := by
  let μ := ((TransitiveClass.ordinal_iff a.val).mp a.ordinal).toOrdinal
  have oldPoint : (⟨μ.val, oldOrd μ⟩ : Subtype P) = a.val := Subtype.ext rfl
  have newPoint : (⟨μ.val, newOrd μ⟩ : Subtype Q) = e.toEmbedding a.val := Subtype.ext (reads a.val).symm
  have bound : (cumulativeLevel (⟨μ.val, oldOrd μ⟩ : Subtype P)).val =
      (cumulativeLevel a.val).val := congrArg (fun x : Subtype P => (cumulativeLevel x).val) oldPoint
  have same := relative_rank_agreement oldOrd newOrd μ _ bound agreement
  rw [newPoint] at same
  exact Subtype.ext ((reads _).trans same.symm)

variable {Y k : V} (d : DiagonalGround Y k)
local notation "A" => ConstructiblePoint Y
local notation "B" => ExtendedPoint Y k

theorem DiagonalGround.level_eq [A↓[ℒₛₑₜ] ⊧* 𝗭𝗙] [B↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    (a : Ordinal A) (cap : (cumulativeLevel a.val : A) ⊆ basePoint Y) :
    let f : A ↪ B := d.inclusion.toEmbedding
    f (cumulativeLevel a.val) = (cumulativeLevel (f a.val) : B) := by
  have bound : (cumulativeLevel a.val).val ⊆ Y := (TransitiveClass.subset_iff _ _).mp cap
  have agreement (x : V) (hx : x ⊆ (cumulativeLevel a.val).val) :
      OpenTuring.SetTheory.Classes.RelativeConstructible Y x ↔
      OpenTuring.SetTheory.Classes.RelativeConstructible (extensionBase Y k) x :=
    ⟨extension_contains_class d.transitive k, d.subsets x (subset_trans hx bound)⟩
  let e : MembershipEndEmbedding A B := d.inclusion
  have reads (a : A) : (e.toEmbedding a).val = a.val := d.inclusion_value a
  change e.toEmbedding (cumulativeLevel a.val) = (cumulativeLevel (e.toEmbedding a.val) : B)
  exact maps_level_of_agreement
    (P := OpenTuring.SetTheory.Classes.RelativeConstructible Y)
    (Q := OpenTuring.SetTheory.Classes.RelativeConstructible (extensionBase Y k))
    (OpenTuring.SetTheory.Classes.ordinal_in_class Y) (OpenTuring.SetTheory.Classes.ordinal_in_class (extensionBase Y k)) e reads a agreement

end OpenTuring.SetTheory.Forcing
