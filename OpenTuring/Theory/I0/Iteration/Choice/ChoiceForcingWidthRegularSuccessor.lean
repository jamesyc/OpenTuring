module
public import OpenTuring.Theory.I0.Iteration.Choice.ChoiceForcingWidthRegularFactor

public section

open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.SetTheory.Forcing.Iteration
open OpenTuring.Theory.I0.Iteration
open OpenTuring.SetTheory (MembershipEndEmbedding)
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.OrdinalChoice
open OpenTuring.SetTheory.Rank (cumulativeLevel)
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] [Countable V]
variable {cuts widths ranks : V} {height : Ordinal V}
variable (h : History cuts widths ranks height.val) (nonzero : (∅ : V) ∉ cuts)
local notation "S" => posets h.graph
local notation "O" => orders h.graph
local notation "P[" i "]" => limitPoset S cuts i
local notation "R[" i "]" => limitOrder S O cuts i

/-- The width inherited from the preceding stage's inaccessible target
is regular after the actual successor forcing. -/
theorem History.successor_width_regular (i γ δ : Ordinal V) (hi : i.succ ≤ height)
    (cut : i.succ.val ∉ cuts) (positive : ∀ k ∈ i.succ.val, (∅ : V) ∈ value widths k)
    (source : value widths i.val = γ.val)
    (target : value ranks i.val = δ.val) (low : γ < δ) (nat : (ω : V) ⊆ γ.val)
    (big : Inaccessible δ.val) (small : P[i.val] ∈ cumulativeLevel δ.val)
    (prior :
      let base := h.order_laws_below nonzero i ((le_of_lt i.lt_succ).trans hi)
        (fun k hk => positive k (i.lt_succ.le k hk))
      ∀ H : GroundGeneric (P[i.val]) (Refines (R[i.val])),
        letI := generic_extension_zf base.2.1 H base.1 base.2.2.1 base.2.2.2
        let f := check base.2.1 H base.1 (topThread i.val)
        RegularLength (f γ.val) ∧ ∀ a ∈ f γ.val, HistoryChoice a)
    (G : GroundGeneric (P[i.succ.val]) (Refines (R[i.succ.val]))) :
    let full := h.order_laws_below nonzero i.succ hi positive
    letI := generic_extension_zf full.2.1 G full.1 full.2.2.1 full.2.2.2
    RegularLength (check full.2.1 G full.1 (topThread i.succ.val) δ.val) := by
  let base := h.order_laws_below nonzero i ((le_of_lt i.lt_succ).trans hi) (fun k hk => positive k (i.lt_succ.le k hk))
  let full := h.order_laws_below nonzero i.succ hi positive
  letI := generic_extension_zf full.2.1 G full.1 full.2.2.1 full.2.2.2
  obtain ⟨H,_,extensions⟩ := h.successor_extension_below nonzero i hi cut positive G
  letI := generic_extension_zf base.2.1 H base.1 base.2.2.1 base.2.2.2
  let j := checkEmbedding base.2.1 H base.1 base.2.2.1 base.2.2.2
  obtain ⟨K,e,edges,checks⟩ := extensions
  let g := (j.map_ordinal γ.val γ.ordinal).toOrdinal
  let d := (j.map_ordinal δ.val δ.ordinal).toOrdinal
  let f := check base.2.1 H base.1 (topThread i.val)
  let C := levy (f (value widths i.val)) (cumulativeLevel (f (value ranks i.val)))
  have poset : C = levy g.val (cumulativeLevel d.val) := by
    change levy (j.toEmbedding (value widths i.val)) (cumulativeLevel (j.toEmbedding (value ranks i.val))) =
      levy (j.toEmbedding γ.val) (cumulativeLevel (j.toEmbedding δ.val))
    rw [source,target]
  have gNat : ω ⊆ g.val := j.map_omega ▸ j.map_subset nat
  have gOne : (1 : GenericExtension base.2.1 H base.1) ∈ g.val := gNat _ one_mem_ω
  have dBig : Inaccessible d.val :=
    small_preserves_inaccessible base.2.1 H base.1 base.2.2.1 base.2.2.2 δ big small
  have dOne : (1 : GenericExtension base.2.1 H base.1) ∈ d.val :=
    d.ordinal.toIsTransitive.transitive _ dBig.2.1 _ one_mem_ω
  obtain ⟨reg,dc⟩ := prior H
  have inside : (∅ : GenericExtension base.2.1 H base.1) ∈ C := by
    rw [poset]
    exact levy_empty (gNat _ empty_mem_ω)
  have top (p : GenericExtension base.2.1 H base.1) (hp : p ∈ C) :
      Refines (extensionOrder C) p ∅ := extensionOrder_iff.mpr ⟨hp,inside,empty_subset _⟩
  let E := GenericExtension (extensionOrder_trans C) K (extensionOrder_refl C)
  letI : SetStructure E := by unfold E; infer_instance
  letI : E↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := generic_extension_zf (extensionOrder_trans C) K (extensionOrder_refl C) inside top
  have after := levy_preserves_cutoff_regularity (extensionOrder_trans C) K (extensionOrder_refl C) inside top
    g d ((j.mem_iff _ _).mpr low) gNat (RankForcing.regular_length_succ_closed g gOne reg)
    reg (fun a ha => dc a.val ha) dBig (RankForcing.regular_length_succ_closed d dOne (inaccessible_regular d dBig))
    poset (fun p hp q hq => extensionOrder_iff.trans (by simp only [hp,hq,true_and]))
  have checked : RegularLength (check (extensionOrder_trans C) K (extensionOrder_refl C) ∅
      (check base.2.1 H base.1 (topThread i.val) δ.val)) := after
  exact (regular_length_equiv (W := E) e edges _).mpr ((checks δ.val).symm ▸ checked)

end OpenTuring.SetTheory.Forcing.Iteration
