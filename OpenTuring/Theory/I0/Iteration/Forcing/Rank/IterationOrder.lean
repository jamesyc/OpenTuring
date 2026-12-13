module
public import OpenTuring.Theory.I0.Iteration.Forcing.Rank.Iteration

public section

open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.SetTheory.Forcing.Iteration
open OpenTuring.Theory.I0.Iteration
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Graphs

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- The order assumptions used by generic extensions, including a top
condition. Antisymmetry is unnecessary for orders on forcing names. -/
@[expose] def OrderLaws (P R top : V) : Prop :=
  (∀ p ∈ P, Refines R p p) ∧
  (∀ a ∈ P, ∀ b ∈ P, ∀ c ∈ P, Refines R a b → Refines R b c → Refines R a c) ∧
  top ∈ P ∧ ∀ p ∈ P, Refines R p top

private theorem top_is_function (a : V) : topThread a ∈ ({∅} : V) ^ a := by
  apply mem_function.intro (subset_refl _)
  intro i hi
  refine ⟨∅,mem_prod_iff.mpr ⟨i,hi,∅,by simp,rfl⟩,fun x hx => ?_⟩
  obtain ⟨j,_,y,hy,eq⟩ := mem_prod_iff.mp hx
  exact (kpair_inj eq).2.trans (mem_singleton_iff.mp hy)

private theorem top_value {a i : V} (hi : i ∈ a) : value (topThread a) i = ∅ := by
  letI := IsFunction.of_mem (top_is_function a)
  exact value_of_entry (mem_prod_iff.mpr ⟨i,hi,∅,by simp,rfl⟩ : (⟨i,∅⟩ₖ : V) ∈ topThread a)

theorem top_restrict {a b : V} (sub : a ⊆ b) : (topThread b) ↾ a = topThread a := by
  apply function_ext (ClosedChoice.restriction_fn (top_is_function b) sub) (top_is_function a)
  intro i hi y hy _
  exact mem_prod_iff.mpr ⟨i,hi,y,hy,rfl⟩

private theorem top_coordinate (b : Ordinal V) {i : V} (hi : i ∈ b.val) :
    coordinate (topThread b.val) i = (⟨topThread i,∅⟩ₖ : V) := by
  rw [coordinate,top_restrict (b.ordinal.toIsTransitive.transitive _ hi),top_value hi]

/-- An order on all earlier rows gives the order at the limit. The
empty thread is a top condition for direct and inverse limits alike. -/
theorem order_of_rows {steps ords cuts : V} (b : Ordinal V) (nonzero : (∅ : V) ∉ cuts)
    (laws : ∀ i ∈ b.val, OrderLaws (value steps i) (value ords i) (⟨topThread i,∅⟩ₖ : V)) :
    OrderLaws (limitPoset steps cuts b.val) (limitOrder steps ords cuts b.val) (topThread b.val) := by
  have tr := limit_laws (cuts := cuts) (fun i hi => (laws i hi).1) (fun i hi => (laws i hi).2.1)
  have ok : Thread steps cuts b.val (topThread b.val) := by
    have fn := top_is_function b.val
    refine ⟨IsFunction.of_mem fn,domain_eq_of_mem_function fn,fun i hi => ?_,?_⟩
    · exact (top_coordinate b hi).symm ▸ (laws i hi).2.2.1
    · intro α hc ord sub
      have inhabited : IsNonempty α := ne_empty_iff_isNonempty.mp (fun h => nonzero (h ▸ hc))
      obtain ⟨k,hk⟩ := inhabited.nonempty
      exact ⟨k,hk,fun i hi _ => top_value (sub i hi)⟩
  refine ⟨tr.1,tr.2,mem_limit.mpr ok,fun p hp => ?_⟩
  have thread := mem_limit.mp hp
  exact (limitOrder_reads thread ok).mpr fun i hi =>
    (top_coordinate b hi).symm ▸ (laws i hi).2.2.2 _ (thread.legal _ hi)

variable [Countable V] {cuts widths ranks : V} {height : Ordinal V}
variable (h : History cuts widths ranks height.val) (nonzero : (∅ : V) ∉ cuts)
variable (width : ∀ i ∈ height.val, (∅ : V) ∈ value widths i)
local notation "S" => posets h.graph
local notation "O" => orders h.graph
local notation "P[" i "]" => limitPoset S cuts i
local notation "R[" i "]" => limitOrder S O cuts i

include nonzero in
private theorem History.row_laws_below (b : Ordinal V) (le : b ≤ height)
    (positive : ∀ i ∈ b.val, (∅ : V) ∈ value widths i) :
    ∀ i ∈ b.val, OrderLaws (value S i) (value O i) (⟨topThread i,∅⟩ₖ : V) := by
  let good (i : V) := i ∈ b.val → OrderLaws (value S i) (value O i) (⟨topThread i,∅⟩ₖ : V)
  have d : ℒₛₑₜ-predicate[V] good := by
    unfold good OrderLaws Refines topThread
    definability
  have all : ∀ a : Ordinal V, good a.val := by
    apply transfinite_induction good d
    intro a earlier ha
    have prior := order_of_rows (steps := S) (ords := O) a nonzero fun i hi =>
      earlier (a.ordinal.of_mem hi).toOrdinal hi (b.ordinal.toIsTransitive.transitive a.val ha i hi)
    have law := levy_successor_stage prior.2.1 prior.1 prior.2.2.1 prior.2.2.2 (value widths a.val) (value ranks a.val) (positive _ ha)
    rw [h.poset_at (le _ ha),h.order_at (le _ ha)]
    simp only [stageAt,kpair.π₁_kpair,kpair.π₂_kpair]
    exact ⟨law.1,law.2.1,law.2.2.1,law.2.2.2.1⟩
  exact fun i hi => all (b.ordinal.of_mem hi).toOrdinal hi

include nonzero width in
theorem History.row_laws : ∀ i ∈ height.val, OrderLaws (value S i) (value O i) (⟨topThread i,∅⟩ₖ : V) :=
  h.row_laws_below nonzero height le_rfl width

include nonzero in
theorem History.order_laws_below (a : Ordinal V) (le : a ≤ height)
    (positive : ∀ i ∈ a.val, (∅ : V) ∈ value widths i) :
    OrderLaws (P[a.val]) (R[a.val]) (topThread a.val) :=
  order_of_rows a nonzero (h.row_laws_below nonzero a le positive)

include nonzero width in
theorem History.order_laws (a : Ordinal V) (le : a ≤ height) : OrderLaws (P[a.val]) (R[a.val]) (topThread a.val) :=
  h.order_laws_below nonzero a le fun i hi => width i (le i hi)

include nonzero in
theorem History.prefix_stable_below {i : V} (hi : i ∈ height.val)
    (positive : ∀ k ∈ i, (∅ : V) ∈ value widths k) :
    PrefixStable (P[i]) (R[i]) (value S i) (value O i) := by
  let α := (height.ordinal.of_mem hi).toOrdinal
  have prior := h.order_laws_below nonzero α (le_of_lt (show α < height from hi)) positive
  rw [h.poset_at hi,h.order_at hi]
  simp only [stageAt,kpair.π₁_kpair,kpair.π₂_kpair]
  exact successor_stable prior.2.1 prior.1 prior.2.2.1 prior.2.2.2

include nonzero in
theorem History.restrictionGraph_exact_lift_below (a b : Ordinal V) (ab : a ≤ b) (bh : b ≤ height)
    (positive : ∀ k ∈ b.val, (∅ : V) ∈ value widths k)
    (p : V) (hp : p ∈ P[b.val]) (q : V) (hq : q ∈ P[a.val])
    (below : Refines (R[a.val]) q (value (restrictionGraph (P[b.val]) a.val) p)) :
    ∃ r ∈ P[b.val], Refines (R[b.val]) r p ∧ value (restrictionGraph (P[b.val]) a.val) r = q := by
  obtain ⟨r,hr,strong,eq⟩ := lift_restriction ab (mem_limit.mp hp) (mem_limit.mp hq)
    (restrictionGraph_reads hp ▸ below)
    (fun i hi => h.prefix_stable_below nonzero (bh i hi) fun k hk =>
      positive k (b.ordinal.toIsTransitive.transitive _ hi _ hk))
  exact ⟨r,mem_limit.mpr hr,strong,(restrictionGraph_reads (mem_limit.mpr hr)).trans eq⟩

include nonzero in
/-- Restriction is an internal order projection with exact lifting.
The splice changes the initial segment to the requested condition. -/
theorem History.restriction_projection_below (a b : Ordinal V) (ab : a ≤ b) (bh : b ≤ height)
    (positive : ∀ k ∈ b.val, (∅ : V) ∈ value widths k) :
    ∃ π ∈ P[a.val] ^ P[b.val],
      (∀ p ∈ P[b.val], value π p = p ↾ a.val) ∧
      (∀ p ∈ P[b.val], ∀ r ∈ P[b.val], Refines (R[b.val]) r p →
        Refines (R[a.val]) (value π r) (value π p)) ∧
      ∀ p ∈ P[b.val], ∀ q ∈ P[a.val], Refines (R[a.val]) q (value π p) →
        ∃ r ∈ P[b.val], Refines (R[b.val]) r p ∧ value π r = q :=
  ⟨restrictionGraph (P[b.val]) a.val,restrictionGraph_function ab,fun _ hp => restrictionGraph_reads hp,
    fun _ hp _ hr rp => restrictionGraph_mono ab hr hp rp,
    h.restrictionGraph_exact_lift_below nonzero a b ab bh positive⟩

include nonzero in
/-- Each full generic induces a generic on every initial segment of
the actual set-coded iteration, using exact lifting by splicing. -/
theorem History.initial_generic_below (a b : Ordinal V) (ab : a ≤ b) (bh : b ≤ height)
    (positive : ∀ k ∈ b.val, (∅ : V) ∈ value widths k)
    (G : GroundGeneric (P[b.val]) (Refines (R[b.val]))) :
    ∃ H : GroundGeneric (P[a.val]) (Refines (R[a.val])), ∀ u,
      H.holds u ↔ u ∈ P[a.val] ∧ ∃ p, G.holds p ∧ Refines (R[a.val]) (p ↾ a.val) u := by
  have law := h.order_laws_below nonzero a (ab.trans bh) (fun k hk => positive k (ab k hk))
  obtain ⟨π,fn,read,mono,lift⟩ := h.restriction_projection_below nonzero a b ab bh positive
  obtain ⟨H,meets⟩ := G.project fn law.1 law.2.1 mono fun p hp q hq below => by
    obtain ⟨r,hr,strong,eq⟩ := lift p hp q hq below
    exact ⟨r,hr,strong,eq.symm ▸ law.1 q hq⟩
  exact ⟨H,fun u => (meets u).trans (and_congr_right fun _ => exists_congr fun p => and_congr_right fun hp => by rw [read p (G.condition _ hp)])⟩

end OpenTuring.SetTheory.Forcing.Iteration
