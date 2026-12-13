module
public import OpenTuring.Theory.I0.Iteration.Forcing.Rank.MasterRow
public import OpenTuring.Theory.I0.Iteration.Forcing.Rank.ResidualInduction

public section

open OpenTuring.OmegaInterpretation
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.SetTheory.Forcing.Iteration
open OpenTuring.Theory.I0.Iteration
open OpenTuring.SetTheory (MembershipEndEmbedding)
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.FirstOrder.MembershipFragment (Elementary)
open OpenTuring.SetTheory.Rank (cumulativeLevel)
open OpenTuring.SetTheory.Graphs FFL.FirstOrder.SetTheory.Replacement
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] [Countable V]
variable {cuts widths ranks graph : V} {κ b height : Ordinal V}
variable (h : History cuts widths ranks height.val) (nonzero : (∅ : V) ∉ cuts)
local notation "S" => posets h.graph
local notation "O" => orders h.graph
local notation "P[" i "]" => limitPoset S cuts i
local notation "R[" i "]" => limitOrder S O cuts i
local notation "A[" i "]" => rankLevyName (P[i]) (R[i]) (topThread i) (value widths i) (value ranks i)

include nonzero in
/-- One successor block of the master construction. If the guard
already absorbs the images on the old prefix, its extension absorbs
all those images throughout the next block. -/
theorem History.master_block {j : V → V} (elem : Elementary (· ∈ ·) j)
    (ab : κ ≤ b) (bh : b ≤ height) (jκ : j κ.val = b.val)
    (code : ∀ x ∈ cumulativeLevel height.val, value graph x = j x)
    (direct : κ.val ∈ cuts) (small : ∀ a ∈ κ.val, value S a ∈ cumulativeLevel κ.val) (oneIn : (1 : V) ∈ κ.val)
    (positive : ∀ i ∈ b.val, (∅ : V) ∈ value widths i)
    (later : ∀ c ∈ cuts, IsOrdinal c → c ⊆ b.val → ¬c ⊆ κ.val → Inaccessible c)
    (moves : ∀ p ∈ P[κ.val], j p ∈ P[b.val])
    (orderImage : ∀ p ∈ P[κ.val], ∀ q ∈ P[κ.val], Refines (R[κ.val]) p q → Refines (R[b.val]) (j p) (j q))
    {guard : V} (guardIn : guard ∈ P[κ.val])
    (baseLower : ∀ p ∈ P[κ.val], ∀ q ∈ P[κ.val], Refines (R[κ.val]) q guard →
      Refines (R[κ.val]) q p → Refines (R[κ.val]) q ((j p) ↾ κ.val))
    (charts : let base := h.order_laws_below nonzero κ (ab.trans bh) (fun k hk => positive k (ab k hk))
      ∀ H : GroundGeneric (P[κ.val]) (Refines (R[κ.val])), H.holds guard →
        letI := generic_extension_zf base.2.1 H base.1 base.2.2.1 base.2.2.2
        let f := check base.2.1 H base.1 (topThread κ.val)
        ∀ B ∈ cumulativeLevel κ.val, IsNonempty B → ∃ α ∈ κ.val, ∃ c ∈ f B ^ f α, range c = f B)
    (widthOrdinal : ∀ i ∈ b.val, IsOrdinal (value widths i))
    (room : ∀ (i : Ordinal V) (ib : i < b), κ ≤ i →
      let l := h.order_laws_below nonzero i (ib.le.trans bh) (fun k hk => positive k (ib.le k hk))
      ∀ K : GroundGeneric (P[i.val]) (Refines (R[i.val])),
        letI := generic_extension_zf l.2.1 K l.1 l.2.2.1 l.2.2.2
        let f := checkEmbedding l.2.1 K l.1 l.2.2.1 l.2.2.2
        ∀ α : Ordinal V, α < κ →
          AdmitsUnions (f.map_ordinal _ (widthOrdinal _ ib)).toOrdinal (f.map_ordinal _ α.ordinal).toOrdinal) :
    ∃ g ∈ P[b.val], g = masterThread S O cuts widths ranks graph κ.val b.val guard ∧ g ↾ κ.val = guard ∧
      ∀ p ∈ P[κ.val], ∀ r ∈ P[b.val], Refines (R[b.val]) r g →
        Refines (R[κ.val]) (r ↾ κ.val) p → Refines (R[b.val]) r (j p) := by
  let base := h.order_laws_below nonzero κ (ab.trans bh) (fun k hk => positive k (ab k hk))
  let low := ab.trans bh
  let pick (p : V) := (⟨masterImage graph (j κ.val) p,p⟩ₖ : V)
  have pickDef : ℒₛₑₜ-function₁[V] pick := by
    have := masterImage_definable graph (j κ.val)
    unfold pick
    definability
  let D := repl pick pickDef (P[κ.val])
  have record {p q : V} : (⟨p,q⟩ₖ : V) ∈ D ↔ q ∈ P[κ.val] ∧ p = j q := by
    constructor
    · intro pq
      obtain ⟨u,hu,eq⟩ := (repl_spec pickDef).mp pq
      have pair : p = masterImage graph (j κ.val) u ∧ q = u := kpair_inj eq
      obtain ⟨same,rfl⟩ := pair
      exact ⟨hu,same.trans (masterImage_reads elem κ height low code direct small hu)⟩
    · rintro ⟨hq,rfl⟩
      exact (repl_spec pickDef).mpr ⟨q,hq,congrArg (fun x : V => (⟨x,q⟩ₖ : V))
        (masterImage_reads elem κ height low code direct small hq).symm⟩
  have sub : D ⊆ P[b.val] ×ˢ P[κ.val] := by
    intro z hz
    obtain ⟨p,hp,rfl⟩ := (repl_spec pickDef).mp hz
    change (⟨masterImage graph (j κ.val) p,p⟩ₖ : V) ∈ P[b.val] ×ˢ P[κ.val]
    rw [masterImage_reads elem κ height low code direct small hp]
    exact kpair_mem_iff.mpr ⟨moves p hp,hp⟩
  obtain ⟨g,computed,seq,dom,initial,labels,support⟩ := master_thread elem κ b height low ab jκ code direct small base guardIn later moves
  letI := seq.1
  have gf : g ∈ range g ^ b.val := dom ▸ IsFunction.mem_function g
  have pool (i : V) (hi : i ∈ b.val) (late : i ∉ κ.val) : value g i ∈ ℘ (nameEntries (P[i]) (A[i])) := by
    rw [labels i hi late]
    exact conditionalUnion_allowed _ _ _ _ _ _ _ _
  have labels' (i : Ordinal V) (ib : i < b) (ci : κ ≤ i) :
      value g i.val = masterName S O cuts widths ranks κ.val (j κ.val) graph i.val := by
    rw [jκ]
    exact labels _ ib (not_lt_of_ge ci)
  have smallPrefix {x : V} (hx : x ∈ P[b.val]) : x ↾ κ.val ∈ P[κ.val] :=
    mem_limit.mpr ((mem_limit.mp hx).restrict ab κ.ordinal)
  have baseActive (H : GroundGeneric (P[κ.val]) (Refines (R[κ.val]))) (guardOn : H.holds guard)
      (p : V) (hp : H.holds p) : H.holds ((j p) ↾ κ.val) := by
    obtain ⟨q,hq,qg,qp⟩ := H.directed guardOn hp
    exact H.weakens hq (smallPrefix (moves p (H.condition _ hp)))
      (baseLower p (H.condition _ hp) q (H.condition _ hq) qg qp)
  obtain ⟨valid,lower⟩ := h.mixed_thread_lower (D := D) nonzero ab bh positive guardIn gf initial support sub pool
    (fun i ib ci K _ H project guardOn activate => by
      let row := h.order_laws_below nonzero i (ib.le.trans bh) (fun k hk => positive k (ib.le k hk))
      have active (q : V) (hq : H.holds q) : K.holds ((j q) ↾ i.val) :=
        activate (j q) q (record.mpr ⟨H.condition _ hq,rfl⟩) hq (baseActive H guardOn q hq)
      have result := h.master_row_union elem ci ib bh jκ code direct small oneIn base row H K project moves orderImage active
        (widthOrdinal _ ib) (charts H guardOn) (room i ib ci K)
      refine ⟨(labels' i ib ci).symm ▸ result.1,fun p q pair hq => ?_⟩
      have same := (record.mp pair).2
      rw [same,labels' i ib ci]
      exact result.2 q hq)
  refine ⟨g,valid,computed,initial,fun p hp r hr rg rp => ?_⟩
  have rg' := restrictionGraph_mono ab hr valid rg
  rw [restrictionGraph_reads hr,restrictionGraph_reads valid,initial] at rg'
  exact lower (j p) p (record.mpr ⟨hp,rfl⟩) r hr rg rp (baseLower p hp _ (smallPrefix hr) rg' rp)

end OpenTuring.SetTheory.Forcing.Iteration
