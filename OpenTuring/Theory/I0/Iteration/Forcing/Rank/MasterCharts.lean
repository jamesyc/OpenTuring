module
public import OpenTuring.Theory.I0.Iteration.Choice.ChoiceForcingWidthRegularSuccessor
public import OpenTuring.Theory.I0.Iteration.Forcing.Rank.MasterFamily
public import OpenTuring.Theory.I0.Iteration.Forcing.Rank.ResidualRows

public section

open OpenTuring.OmegaInterpretation
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.SetTheory.Forcing.Iteration
open OpenTuring.Theory.I0.Iteration
open OpenTuring.SetTheory (MembershipEndEmbedding)
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Rank (cumulativeLevel)
open OpenTuring.SetTheory.Graphs
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] [Countable V]
variable {cuts widths ranks : V} {height : Ordinal V}
variable (h : History cuts widths ranks height.val) (nonzero : (∅ : V) ∉ cuts)
local notation "S" => posets h.graph
local notation "O" => orders h.graph
local notation "P[" i "]" => limitPoset S cuts i
local notation "R[" i "]" => limitOrder S O cuts i

private def reverseEmbedding {M N : Type} [SetStructure M] [SetStructure N]
    (e : M ≃ N) (edges : ∀ a b, a ∈ b ↔ e a ∈ e b) : MembershipEndEmbedding N M where
  toEmbedding := e.symm.toEmbedding
  mem_image := by
    intro z x
    constructor
    · intro inside
      exact ⟨e z,by simpa only [Equiv.apply_symm_apply] using (edges _ _).mp inside,(e.symm_apply_apply z).symm⟩
    · rintro ⟨y,hy,rfl⟩
      apply (edges _ _).mpr
      simpa only [Equiv.apply_symm_apply] using hy

/-- The ordinal chart added by one actual collapse can be read in
any later prefix model. Its domain is the checked width at that row. -/
theorem History.ground_chart_after_collapse (i b γ δ : Ordinal V) (ib : i.succ ≤ b) (bh : b ≤ height)
    (noCut : i.succ.val ∉ cuts) (positive : ∀ k ∈ b.val, (∅ : V) ∈ value widths k)
    (widthEq : value widths i.val = γ.val) (rankEq : value ranks i.val = δ.val)
    (nat : (ω : V) ⊆ γ.val) {A : V} (small : A ∈ cumulativeLevel δ.val) (pop : IsNonempty A)
    (regular :
      let law := h.order_laws_below nonzero i ((i.lt_succ.le.trans ib).trans bh)
        (fun k hk => positive k ((i.lt_succ.le.trans ib) k hk))
      ∀ H : GroundGeneric (P[i.val]) (Refines (R[i.val])),
        letI := generic_extension_zf law.2.1 H law.1 law.2.2.1 law.2.2.2
        RegularLength (check law.2.1 H law.1 (topThread i.val) γ.val))
    (G : GroundGeneric (P[b.val]) (Refines (R[b.val]))) :
    let full := h.order_laws_below nonzero b bh positive
    letI := generic_extension_zf full.2.1 G full.1 full.2.2.1 full.2.2.2
    let f := check full.2.1 G full.1 (topThread b.val)
    ∃ c ∈ f A ^ f γ.val, range c = f A := by
  let full := h.order_laws_below nonzero b bh positive
  let succLaw := h.order_laws_below nonzero i.succ (ib.trans bh) (fun k hk => positive k (ib k hk))
  let law := h.order_laws_below nonzero i ((i.lt_succ.le.trans ib).trans bh)
    (fun k hk => positive k ((i.lt_succ.le.trans ib) k hk))
  letI := generic_extension_zf full.2.1 G full.1 full.2.2.1 full.2.2.2
  let F := checkEmbedding full.2.1 G full.1 full.2.2.1 full.2.2.2
  obtain ⟨J,projects⟩ := h.initial_generic_below nonzero i.succ b ib bh positive G
  letI := generic_extension_zf succLaw.2.1 J succLaw.1 succLaw.2.2.1 succLaw.2.2.2
  let Scheck := checkEmbedding succLaw.2.1 J succLaw.1 succLaw.2.2.1 succLaw.2.2.2
  let π := restrictionGraph (P[b.val]) i.succ.val
  have pi : π ∈ P[i.succ.val] ^ P[b.val] := restrictionGraph_function ib
  have proj (q : V) : J.holds q ↔ q ∈ P[i.succ.val] ∧ ∃ p, G.holds p ∧ Refines (R[i.succ.val]) (value π p) q :=
    (projects q).trans (and_congr_right fun _ => exists_congr fun p =>
      and_congr_right fun hp => by rw [restrictionGraph_reads (G.condition _ hp)])
  obtain ⟨filter,filterRead⟩ := projected_filter_set full.2.1 G full.1 full.2.2.1 full.2.2.2 pi J proj
  let inclusion := intermediateEmbedding succLaw.2.1 J succLaw.1 F filterRead
  have old (x : V) : inclusion.toEmbedding (Scheck.toEmbedding x) = F.toEmbedding x :=
    intermediateEmbedding_check succLaw.2.1 J succLaw.1 succLaw.2.2.1 succLaw.2.2.2 F filterRead x
  obtain ⟨H,_,extension⟩ := h.successor_extension_below nonzero i (ib.trans bh) noCut (fun k hk => positive k (ib k hk)) J
  letI := generic_extension_zf law.2.1 H law.1 law.2.2.1 law.2.2.2
  let j := checkEmbedding law.2.1 H law.1 law.2.2.1 law.2.2.2
  obtain ⟨K,e,edges,checks⟩ := extension
  let g := (j.map_ordinal γ.val γ.ordinal).toOrdinal
  let X := cumulativeLevel (j.toEmbedding δ.val)
  let f := check law.2.1 H law.1 (topThread i.val)
  let C := levy (f (value widths i.val)) (cumulativeLevel (f (value ranks i.val)))
  have poset : C = levy g.val X := by
    change levy (f (value widths i.val)) (cumulativeLevel (f (value ranks i.val))) = levy (f γ.val) (cumulativeLevel (f δ.val))
    rw [widthEq,rankEq]
  let reg := regular H
  have naturals : ω ⊆ g.val := j.map_omega ▸ j.map_subset nat
  have zero := naturals _ empty_mem_ω
  have oneIn := naturals _ one_mem_ω
  have closed := RankForcing.regular_length_succ_closed g oneIn reg
  have card (x : GenericExtension law.2.1 H law.1) (hx : x ∈ g.val) :
      ¬∃ c ∈ g.val ^ x, range c = g.val := by
    rintro ⟨c,ct,onto⟩
    obtain ⟨y,hy,cap⟩ := reg x hx c ct
    exact mem_irrefl y (cap y (onto.symm ▸ hy))
  have inC : (∅ : GenericExtension law.2.1 H law.1) ∈ C := by
    rw [poset]
    exact levy_empty zero
  have top (p : GenericExtension law.2.1 H law.1) (hp : p ∈ C) :
      Refines (extensionOrder C) p ∅ := extensionOrder_iff.mpr ⟨hp,inC,empty_subset _⟩
  let E := GenericExtension (extensionOrder_trans C) K (extensionOrder_refl C)
  letI : SetStructure E := by unfold E; infer_instance
  letI : E↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := generic_extension_zf (extensionOrder_trans C) K (extensionOrder_refl C) inC top
  have mapped : j.toEmbedding A ∈ X := RankForcing.map_level_subset j δ _ ((j.mem_iff _ _).mpr small)
  obtain ⟨y,hy⟩ := pop
  obtain ⟨c,cf,onto⟩ := generic_levy_column (extensionOrder_trans C) K (extensionOrder_refl C) inC top
    poset (fun p hp q hq => extensionOrder_iff.trans (by simp only [hp,hq,true_and])) closed zero card mapped
    ⟨j.toEmbedding y,(j.mem_iff _ _).mpr hy⟩
  let back := reverseEmbedding (N := E) e edges
  let v := check (extensionOrder_trans C) K (extensionOrder_refl C) ∅
  let move := fun z : E => inclusion.toEmbedding (back.toEmbedding z)
  have commutes (x : V) : move (v (f x)) = F.toEmbedding x := by
    change inclusion.toEmbedding (e.symm (v (f x))) = _
    have eq : e (Scheck.toEmbedding x) = v (f x) := checks x
    have backEq : e.symm (v (f x)) = Scheck.toEmbedding x :=
      (congrArg e.symm eq).symm.trans (e.symm_apply_apply _)
    exact (congrArg inclusion.toEmbedding backEq).trans (old x)
  have backFn := back.map_function cf
  have cf' := inclusion.map_function backFn
  have onto' := inclusion.map_onto backFn (back.map_onto cf onto)
  change move c ∈ move (v (f A)) ^ move (v (f γ.val)) at cf'
  change range (move c) = move (v (f A)) at onto'
  rw [commutes A,commutes γ.val] at cf'
  rw [commutes A] at onto'
  exact ⟨_,cf',onto'⟩

end OpenTuring.SetTheory.Forcing.Iteration
