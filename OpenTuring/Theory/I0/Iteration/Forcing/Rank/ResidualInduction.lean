module
public import OpenTuring.Theory.I0.Iteration.Forcing.Rank.ResidualRows

public section

open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.SetTheory.Forcing.Iteration
open OpenTuring.Theory.I0.Iteration
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Graphs
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {S O cuts D g : V} {a b : Ordinal V}
local notation "P[" i "]" => limitPoset S cuts i
local notation "R[" i "]" => limitOrder S O cuts i

/-- Compare rows after deciding on the prefix that a thread belongs
to the selected family. All quantifiers are internal to the ground. -/
private def RowBelow (S O cuts a D g i : V) : Prop :=
  a ⊆ i → ∀ p q : V, (⟨p,q⟩ₖ : V) ∈ D → ∀ z ∈ value S i,
    Refines (value O i) z (coordinate g i) →
    Refines (limitOrder S O cuts a) ((kpair.π₁ z) ↾ a) q →
    Refines (limitOrder S O cuts a) ((kpair.π₁ z) ↾ a) (p ↾ a) →
    Refines (value O i) z (coordinate p i)

private theorem rowBelow_def (S O cuts a D g : V) : ℒₛₑₜ-predicate[V] (RowBelow S O cuts a D g) := by
  letI : ℒₛₑₜ-function₂[V] coordinate := coordinate_defines.to_definable
  let o := limitOrder S O cuts a
  change ℒₛₑₜ-predicate[V] (fun i => a ⊆ i → ∀ p q : V, (⟨p,q⟩ₖ : V) ∈ D → ∀ z ∈ value S i,
    Refines (value O i) z (coordinate g i) → Refines o ((kpair.π₁ z) ↾ a) q →
      Refines o ((kpair.π₁ z) ↾ a) (p ↾ a) → Refines (value O i) z (coordinate p i))
  unfold Refines
  definability

private theorem prefix_comparison {i : Ordinal V} (ai : a ≤ i) (ib : i ≤ b)
    {p q r : V} (hp : p ∈ P[b.val]) (atD : (⟨p,q⟩ₖ : V) ∈ D)
    (valid : Thread S cuts i.val (g ↾ i.val)) (hr : r ∈ P[i.val]) (gp : Refines (R[i.val]) r (g ↾ i.val))
    (decides : Refines (R[a.val]) (r ↾ a.val) q) (pre : Refines (R[a.val]) (r ↾ a.val) (p ↾ a.val))
    {B : V} (gf : g ∈ B ^ b.val) (earlier : ∀ k ∈ i.val, RowBelow S O cuts a.val D g k) :
    Refines (R[i.val]) r (p ↾ i.val) := by
  have tr := mem_limit.mp hr
  have tp := mem_limit.mp hp
  apply (limitOrder_reads tr (tp.restrict ib i.ordinal)).mpr
  intro k hk
  rw [coordinate_restrict tp.function ib i.ordinal hk]
  by_cases early : k ∈ a.val
  · have old := (limitOrder_reads (tr.restrict ai a.ordinal) (tp.restrict (ai.trans ib) a.ordinal)).mp pre k early
    simpa only [coordinate_restrict tr.function ai a.ordinal early,
      coordinate_restrict tp.function (ai.trans ib) a.ordinal early] using old
  · let κ := (i.ordinal.of_mem hk).toOrdinal
    have ak : a ≤ κ := le_of_not_gt early
    have below := (limitOrder_reads tr valid).mp gp k hk
    rw [coordinate_restrict gf ib i.ordinal hk] at below
    have same : (kpair.π₁ (coordinate r k)) ↾ a.val = r ↾ a.val := by
      simp only [coordinate,kpair.π₁_kpair,restrict_restrict_of_subset (show a.val ⊆ k from ak)]
    exact earlier k hk ak p q atD (coordinate r k) (tr.legal k hk) below (same.symm ▸ decides) (same.symm ▸ pre)

variable [Countable V]

omit [Countable V] in
/-- Meet two decisions in the projected filter while staying below
a prescribed condition of the longer filter. -/
theorem refine_selected_prefix {i : Ordinal V} (ai : a ≤ i)
    (base : OrderLaws (P[a.val]) (R[a.val]) (topThread a.val))
    (K : GroundGeneric (P[i.val]) (Refines (R[i.val]))) (H : GroundGeneric (P[a.val]) (Refines (R[a.val])))
    (projects : PrefixFilter a.val K H) {q t x : V}
    (gq : H.holds q) (sp : H.holds t) (active : K.holds x) :
    ∃ r, K.holds r ∧ Refines (R[i.val]) r x ∧ Refines (R[a.val]) (r ↾ a.val) q ∧ Refines (R[a.val]) (r ↾ a.val) t := by
  obtain ⟨u,hu,uq,up⟩ := H.directed gq sp
  obtain ⟨_,v,kv,vu⟩ := (projects u).mp hu
  obtain ⟨r,kr,rv,rg⟩ := K.directed kv active
  have hr := K.condition _ kr
  have hv := K.condition _ kv
  have small {x : V} (hx : x ∈ P[i.val]) := mem_limit.mpr ((mem_limit.mp hx).restrict ai a.ordinal)
  have rv' := restrictionGraph_mono ai hr hv rv
  rw [restrictionGraph_reads hr,restrictionGraph_reads hv] at rv'
  have ru := base.2.1 _ (small hr) _ (small hv) u (H.condition u hu) rv' vu
  have leq := base.2.1 _ (small hr) u (H.condition u hu) q (H.condition q gq) ru uq
  have lep := base.2.1 _ (small hr) u (H.condition u hu) _ (H.condition _ sp) ru up
  exact ⟨r,kr,rg,leq,lep⟩

omit [Countable V] in
/-- Directedness in the intermediate generic gives one condition
whose prefix makes both decisions. This passes the inductive comparison
to the interpretation of the next row. -/
private theorem active_thread_prefix {i : Ordinal V} (ai : a ≤ i) (ib : i ≤ b)
    (base : OrderLaws (P[a.val]) (R[a.val]) (topThread a.val))
    (K : GroundGeneric (P[i.val]) (Refines (R[i.val]))) (H : GroundGeneric (P[a.val]) (Refines (R[a.val])))
    (projects : PrefixFilter a.val K H) {p q : V} (hp : p ∈ P[b.val]) (hit : (⟨p,q⟩ₖ : V) ∈ D)
    (gq : H.holds q) (sp : H.holds (p ↾ a.val))
    (valid : Thread S cuts i.val (g ↾ i.val)) (active : K.holds (g ↾ i.val))
    {B : V} (gf : g ∈ B ^ b.val) (earlier : ∀ k ∈ i.val, RowBelow S O cuts a.val D g k) :
    K.holds (p ↾ i.val) := by
  obtain ⟨r,kr,rg,leq,lep⟩ := refine_selected_prefix ai base K H projects gq sp active
  have hr := K.condition _ kr
  exact K.weakens kr (mem_limit.mpr ((mem_limit.mp hp).restrict ib i.ordinal))
    (prefix_comparison ai ib hp hit valid hr rg leq lep gf earlier)

section History
variable {widths ranks : V} {height : Ordinal V}
variable (h : History cuts widths ranks height.val) (nonzero : (∅ : V) ∉ cuts)
local notation "S₀" => posets h.graph
local notation "O₀" => orders h.graph
local notation "T[" i "]" => limitPoset S₀ cuts i
local notation "U[" i "]" => limitOrder S₀ O₀ cuts i
local notation "A[" i "]" => rankLevyName (T[i]) (U[i]) (topThread i) (value widths i) (value ranks i)

include nonzero in
/-- Legality and strength of the mixed thread follow by internal induction
over its rows. A decision weight and a thread's initial restriction may be
different conditions in the prefix generic. Directedness keeps both. -/
theorem History.mixed_thread_lower (ab : a ≤ b) (bh : b ≤ height)
    (pos : ∀ k ∈ b.val, (∅ : V) ∈ value widths k)
    {guard B : V} (inGuard : guard ∈ T[a.val]) (gf : g ∈ B ^ b.val) (initialEq : g ↾ a.val = guard)
    (support : Support cuts b.val g) (sub : D ⊆ T[b.val] ×ˢ T[a.val])
    (pool : ∀ i ∈ b.val, i ∉ a.val → value g i ∈ ℘ (nameEntries (T[i]) A[i]))
    (model : ∀ (i : Ordinal V) (ib : i < b) (ai : a ≤ i),
      let l := h.order_laws_below nonzero i (ib.le.trans bh) (fun k hk => pos k (ib.le k hk))
      ∀ K : GroundGeneric (T[i.val]) (Refines (U[i.val])), K.holds (g ↾ i.val) →
      ∀ H : GroundGeneric (T[a.val]) (Refines (U[a.val])), PrefixFilter a.val K H → H.holds guard →
      (∀ p q : V, (⟨p,q⟩ₖ : V) ∈ D → H.holds q → H.holds (p ↾ a.val) → K.holds (p ↾ i.val)) →
        let N := genericNameModel l.2.1 K l.1
        N.val (value g i.val) ∈ N.val A[i.val] ∧
          ∀ p q : V, (⟨p,q⟩ₖ : V) ∈ D → H.holds q → N.val (value p i.val) ⊆ N.val (value g i.val)) :
    g ∈ T[b.val] ∧ ∀ p q : V, (⟨p,q⟩ₖ : V) ∈ D → ∀ r ∈ T[b.val],
      Refines (U[b.val]) r g → Refines (U[a.val]) (r ↾ a.val) q →
      Refines (U[a.val]) (r ↾ a.val) (p ↾ a.val) → Refines (U[b.val]) r p := by
  let good (i : V) := i ∈ b.val → coordinate g i ∈ value S₀ i ∧ RowBelow S₀ O₀ cuts a.val D g i
  have defined : ℒₛₑₜ-predicate[V] good := by
    have := rowBelow_def S₀ O₀ cuts a.val D g
    letI : ℒₛₑₜ-function₂[V] coordinate := coordinate_defines.to_definable
    unfold good
    definability
  have atD {p q : V} (hit : (⟨p,q⟩ₖ : V) ∈ D) : p ∈ T[b.val] ∧ q ∈ T[a.val] := by
    obtain ⟨u,hu,v,hv,e⟩ := mem_prod_iff.mp (sub _ hit)
    obtain ⟨rfl,rfl⟩ := kpair_inj e
    exact ⟨hu,hv⟩
  have base := h.order_laws_below nonzero a (ab.trans bh) (fun k hk => pos k (ab k hk))
  have all : ∀ i : Ordinal V, good i.val := by
    apply transfinite_induction good defined
    intro i ih ib
    by_cases early : i.val ∈ a.val
    · have cg : coordinate g i.val = coordinate guard i.val := (coordinate_restrict gf ab a.ordinal early).symm.trans (congrArg (fun x : V => coordinate x i.val) initialEq)
      exact ⟨cg.symm ▸ (mem_limit.mp inGuard).legal i.val early,fun ai => (not_le_of_gt (show i < a from early) ai).elim⟩
    · have ai : a ≤ i := le_of_not_gt early
      let li := h.order_laws_below nonzero i ((show i < b from ib).le.trans bh) (fun k hk => pos k ((show i < b from ib).le k hk))
      have prior (k : V) (hk : k ∈ i.val) := ih (i.ordinal.of_mem hk).toOrdinal hk ((show i < b from ib).le k hk)
      have ff := ClosedChoice.restriction_fn gf (show i ≤ b from le_of_lt ib)
      have valid : Thread S₀ cuts i.val (g ↾ i.val) := ⟨IsFunction.of_mem ff,domain_eq_of_mem_function ff,
        fun k hk => (coordinate_restrict gf (show i ≤ b from le_of_lt ib) i.ordinal hk).symm ▸ (prior k hk).1,
        support.restrict gf (show i ≤ b from le_of_lt ib)⟩
      have read (K : GroundGeneric (T[i.val]) (Refines (U[i.val]))) (gk : K.holds (g ↾ i.val)) :
          let N := genericNameModel li.2.1 K li.1
          N.val (value g i.val) ∈ N.val A[i.val] ∧
            ∀ p q : V, (⟨p,q⟩ₖ : V) ∈ D → ∀ r, K.holds r → Refines (U[a.val]) (r ↾ a.val) q →
              N.val (value p i.val) ⊆ N.val (value g i.val) := by
        obtain ⟨H,proj⟩ := h.initial_generic_below nonzero a i ai ((show i < b from ib).le.trans bh)
          (fun k hk => pos k ((show i < b from ib).le k hk)) K
        have hg := (proj guard).mpr ⟨inGuard,_,gk,by rw [restrict_restrict_of_subset ai,initialEq]; exact base.1 guard inGuard⟩
        have step := model i ib ai K gk H proj hg (fun p q hit gq sp =>
          active_thread_prefix ai (le_of_lt ib) base K H proj (atD hit).1 hit gq sp valid gk gf (fun k hk => (prior k hk).2))
        exact ⟨step.1,fun p q hit r kr rq => step.2 p q hit ((proj q).mpr ⟨(atD hit).2,r,kr,rq⟩)⟩
      have ps : value S₀ i.val = successorPoset (T[i.val]) (U[i.val]) A[i.val] := (h.levy_row (bh i.val ib)).1
      have os : value O₀ i.val = successorOrder (T[i.val]) (U[i.val]) A[i.val] := (h.levy_row (bh i.val ib)).2
      have gg := mem_limit.mpr valid
      have legal : coordinate g i.val ∈ successorPoset (T[i.val]) (U[i.val]) A[i.val] :=
        (successorPoset_reads _ _ _ _ _).mpr ⟨gg,pool _ ib early,
          (below_iff_every_generic li.2.1 li.1 gg _ _).mpr fun K kg => (read K kg).1⟩
      refine ⟨ps.symm ▸ legal,fun _ p q hit z hz zg zq zp => ?_⟩
      let compare := fun {x y : V} (hx : x ∈ value S₀ i.val) (hy : y ∈ value S₀ i.val) =>
        successorOrder_reads li.2.1 li.1 li.2.2.1 li.2.2.2 (ps ▸ hx) (ps ▸ hy)
      have orig := (compare hz (ps.symm ▸ legal)).mp (os ▸ zg)
      have hp := (atD hit).1
      have pRow := (mem_limit.mp hp).legal i.val ib
      have zPrefix : kpair.π₁ z ∈ T[i.val] :=
        ClosedChoice.fst_mem (successorPoset_subset _ _ _ z (ps ▸ hz))
      have below : Refines (U[i.val]) (kpair.π₁ z) (g ↾ i.val) := by simpa only [coordinate,kpair.π₁_kpair] using orig.1
      have atP := prefix_comparison ai (le_of_lt ib) hp hit valid zPrefix below zq zp gf (fun k hk => (prior k hk).2)
      apply (congrArg (fun o : V => Refines o z (coordinate p i.val)) os).mpr
      apply (compare hz pRow).mpr
      simp only [coordinate,kpair.π₁_kpair,kpair.π₂_kpair]
      refine ⟨atP,fun K kz => ?_⟩
      have kg := K.weakens kz gg below
      have weak := (read K kg).2 p q hit _ kz zq
      exact subset_trans weak (by simpa only [coordinate,kpair.π₂_kpair] using orig.2 K kz)
  have gg : Thread S₀ cuts b.val g := ⟨IsFunction.of_mem gf,domain_eq_of_mem_function gf,
    fun i hi => (all (b.ordinal.of_mem hi).toOrdinal hi).1,support⟩
  letI := gg.fn
  have eq : g ↾ b.val = g := IsFunction.restrict_eq_self g b.val (gg.length ▸ subset_refl _)
  refine ⟨mem_limit.mpr gg,fun p q hit r hr rg rq rp => ?_⟩
  have hp := (atD hit).1
  have tp := mem_limit.mp hp
  letI := tp.fn
  have out := prefix_comparison ab (le_refl b) hp hit (eq.symm ▸ gg) hr (eq.symm ▸ rg) rq rp gf
    (fun k hk => (all (b.ordinal.of_mem hk).toOrdinal hk).2)
  rwa [IsFunction.restrict_eq_self p b.val (tp.length ▸ subset_refl _)] at out

end History
end OpenTuring.SetTheory.Forcing.Iteration
