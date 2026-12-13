module
public import OpenTuring.Theory.I0.Iteration.Forcing.Rank.IterationOrder
public import OpenTuring.SetTheory.Forcing.Rank.Separative

public section

open OpenTuring.OmegaInterpretation
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.SetTheory.Forcing.Iteration
open OpenTuring.Theory.I0.Iteration
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Graphs
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] [Countable V]
variable {cuts widths ranks : V} {height : Ordinal V}
variable (h : History cuts widths ranks height.val) (nonzero : (∅ : V) ∉ cuts)
local notation "S" => posets h.graph
local notation "O" => orders h.graph
local notation "P[" i "]" => limitPoset S cuts i
local notation "R[" i "]" => limitOrder S O cuts i

/-- The initial filter of a generic for a longer thread order. -/
@[expose] def PrefixFilter {P Q o v : V} (a : V) (G : GroundGeneric P (Refines o)) (H : GroundGeneric Q (Refines v)) :=
  ∀ x, H.holds x ↔ x ∈ Q ∧ ∃ r, G.holds r ∧ Refines v (r ↾ a) x

omit [Countable V] in
theorem History.levy_row {i : V} (hi : i ∈ height.val) :
    let A := rankLevyName (P[i]) (R[i]) (topThread i) (value widths i) (value ranks i)
    value S i = successorPoset (P[i]) (R[i]) A ∧ value O i = successorOrder (P[i]) (R[i]) A := by
  constructor <;> simp only [h.poset_at hi,h.order_at hi,stageAt,kpair.π₁_kpair,kpair.π₂_kpair]

variable {a i b : Ordinal V}
variable (ai : a ≤ i) (ib : i ≤ b) (bh : b ≤ height)
variable (pos : ∀ k ∈ b.val, (∅ : V) ∈ value widths k)

include nonzero ib bh pos in
theorem History.generic_through_prefix (H : GroundGeneric (P[i.val]) (Refines (R[i.val])))
    {p : V} (hp : p ∈ P[b.val]) (active : H.holds (p ↾ i.val)) :
    ∃ G : GroundGeneric (P[b.val]) (Refines (R[b.val])), G.holds p ∧ PrefixFilter i.val G H := by
  let lb := h.order_laws_below nonzero b bh pos
  let li := h.order_laws_below nonzero i (ib.trans bh) (fun k hk => pos k (ib k hk))
  obtain ⟨π,fn,atP,mono,lift⟩ := h.restriction_projection_below nonzero i b ib bh pos
  obtain ⟨G,gp,proj⟩ := full_generic_above_prefix li.2.1 li.1 H li.2.2.1 li.2.2.2 lb.2.1 fn mono lift lb.1 hp ((atP p hp).symm ▸ active)
  exact ⟨G,gp,fun x => (proj x).trans (and_congr_right fun _ => exists_congr fun r =>
    and_congr_right fun gr => by rw [atP r (G.condition r gr)])⟩

include nonzero ai ib bh pos in
theorem History.prefix_filter_trans {G : GroundGeneric (P[b.val]) (Refines (R[b.val]))}
    {K : GroundGeneric (P[i.val]) (Refines (R[i.val]))} {H : GroundGeneric (P[a.val]) (Refines (R[a.val]))}
    (upper : PrefixFilter i.val G K) (lower : PrefixFilter a.val K H) : PrefixFilter a.val G H := by
  have law := h.order_laws_below nonzero a (ai.trans (ib.trans bh)) (fun k hk => pos k ((ai.trans ib) k hk))
  have mid := h.order_laws_below nonzero i (ib.trans bh) (fun k hk => pos k (ib k hk))
  obtain ⟨π,_,atP,mono⟩ := restriction_map S O cuts ai
  intro x
  constructor
  · intro hx
    obtain ⟨ok,q,hq,qx⟩ := (lower x).mp hx
    obtain ⟨qi,p,gp,pq⟩ := (upper q).mp hq
    have pi := mem_limit.mpr ((mem_limit.mp (G.condition p gp)).restrict ib i.ordinal)
    have le := mono _ pi q qi pq
    rw [atP _ pi,atP _ qi,restrict_restrict_of_subset ai] at le
    exact ⟨ok,p,gp,law.2.1 _ (mem_limit.mpr ((mem_limit.mp (G.condition p gp)).restrict (ai.trans ib) a.ordinal))
      _ (mem_limit.mpr ((mem_limit.mp qi).restrict ai a.ordinal)) _ ok le qx⟩
  · rintro ⟨ok,p,gp,px⟩
    have pi := mem_limit.mpr ((mem_limit.mp (G.condition p gp)).restrict ib i.ordinal)
    have kp := (upper _).mpr ⟨pi,p,gp,mid.1 _ pi⟩
    exact (lower x).mpr ⟨ok,_,kp,by rwa [restrict_restrict_of_subset ai]⟩

include nonzero bh pos in
/-- If every full generic containing p over this prefix also contains q,
the interpreted rows of p and q are compatible. This applies even when
the residual order compares the threads only after separative modification. -/
theorem History.compatible_rows (lt : i < b)
    (K : GroundGeneric (P[i.val]) (Refines (R[i.val]))) {p q : V}
    (hp : p ∈ P[b.val]) (hq : q ∈ P[b.val]) (active : K.holds (p ↾ i.val))
    (below : ∀ G : GroundGeneric (P[b.val]) (Refines (R[b.val])), PrefixFilter i.val G K → G.holds p → G.holds q) :
    let law := h.order_laws_below nonzero i (lt.le.trans bh) (fun k hk => pos k (lt.le k hk))
    let N := genericNameModel law.2.1 K law.1
    ∃ r ∈ P[b.val], K.holds (r ↾ i.val) ∧
      N.val (value p i.val) ⊆ N.val (value r i.val) ∧ N.val (value q i.val) ⊆ N.val (value r i.val) := by
  let law := h.order_laws_below nonzero i (lt.le.trans bh) (fun k hk => pos k (lt.le k hk))
  let N := genericNameModel law.2.1 K law.1
  obtain ⟨G,gp,proj⟩ := h.generic_through_prefix nonzero lt.le bh pos K hp active
  obtain ⟨r,gr,rp,rq⟩ := G.directed gp (below G proj gp)
  have hr := G.condition r gr
  have ri := mem_limit.mpr ((mem_limit.mp hr).restrict lt.le i.ordinal)
  have kr := (proj _).mpr ⟨ri,r,gr,law.1 _ ri⟩
  let A := rankLevyName (P[i.val]) (R[i.val]) (topThread i.val) (value widths i.val) (value ranks i.val)
  have hi : i.val ∈ height.val := bh i.val lt
  have step : value S i.val = successorPoset (P[i.val]) (R[i.val]) A := (h.levy_row hi).1
  have ord : value O i.val = successorOrder (P[i.val]) (R[i.val]) A := (h.levy_row hi).2
  have sub {s : V} (hs : s ∈ P[b.val]) (rs : Refines (R[b.val]) r s) :
      N.val (value s i.val) ⊆ N.val (value r i.val) := by
    have cmp := (limitOrder_reads (mem_limit.mp hr) (mem_limit.mp hs)).mp rs i.val lt
    have read := (successorOrder_reads law.2.1 law.1 law.2.2.1 law.2.2.2
      (step ▸ (mem_limit.mp hr).legal i.val lt) (step ▸ (mem_limit.mp hs).legal i.val lt)).mp (ord ▸ cmp)
    simpa only [coordinate,kpair.π₂_kpair] using read.2 K (by simpa only [coordinate,kpair.π₁_kpair] using kr)
  exact ⟨r,hr,kr,sub hp rp,sub hq rq⟩

end OpenTuring.SetTheory.Forcing.Iteration
