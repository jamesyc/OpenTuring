module
public import OpenTuring.SetTheory.Forcing.Ordinals
public import OpenTuring.Theory.I0.Iteration.Forcing.Rank.ResidualGuard
public import OpenTuring.Theory.I0.Iteration.Forcing.Rank.ResidualInduction
public import OpenTuring.Theory.I0.Iteration.Forcing.Rank.ResidualRowUnion

public section

open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory.Graphs (function_value_entry)

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.SetTheory.Forcing.Iteration
open OpenTuring.Theory.I0.Iteration
open OpenTuring.SetTheory (MembershipEndEmbedding)
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.FirstOrder.MembershipFragment (Formula)
open OpenTuring.SetTheory.Rank (cumulativeLevel)
open OpenTuring.SetTheory.Graphs
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] [Countable V]
variable {cuts widths ranks : V} {height a b : Ordinal V}
variable (h : History cuts widths ranks height.val) (nonzero : (∅ : V) ∉ cuts)
local notation "S" => posets h.graph
local notation "O" => orders h.graph
local notation "P[" i "]" => limitPoset S cuts i
local notation "R[" i "]" => limitOrder S O cuts i

/-- A chain may be new over the ground. Decide its range in the initial
generic, mix the selected names at each later coordinate, and test the
result against every full generic projecting to that initial filter. -/
theorem History.residual_sequence_bound (ab : a ≤ b) (bh : b ≤ height) (α : Ordinal V)
    (pos : ∀ k ∈ b.val, (∅ : V) ∈ value widths k)
    (base : OrderLaws (P[a.val]) (R[a.val]) (topThread a.val)) (H : GroundGeneric (P[a.val]) (Refines (R[a.val])))
    (ord : ∀ i ∈ b.val, IsOrdinal (value widths i))
    (small : ∀ c ∈ cuts, IsOrdinal c → c ⊆ b.val → ¬c ⊆ a.val → Inaccessible c ∧ α.val ∈ c ∧ P[a.val] ∈ cumulativeLevel c)
    (room : ∀ (i : Ordinal V) (ib : i < b), a ≤ i →
      let row := h.order_laws_below nonzero i (ib.le.trans bh) (fun k hk => pos k (ib.le k hk))
      ∀ K : GroundGeneric (P[i.val]) (Refines (R[i.val])),
        letI := generic_extension_zf row.2.1 K row.1 row.2.2.1 row.2.2.2
        let j := checkEmbedding row.2.1 K row.1 row.2.2.1 row.2.2.2
        AdmitsUnions (j.map_ordinal _ (ord _ ib)).toOrdinal (j.map_ordinal _ α.ordinal).toOrdinal) :
    letI := generic_extension_zf base.2.1 H base.1 base.2.2.1 base.2.2.2
    let π := restrictionGraph (P[b.val]) a.val
    let Q := quotientPoset base.2.1 base.1 H (P[b.val]) π (topThread a.val)
    let f := check base.2.1 H base.1 (topThread a.val)
    let o := separativeOrder Q (f (R[b.val]))
    ∀ chain ∈ Q ^ f α.val, (∀ i ∈ f α.val, ∀ k ∈ i, Refines o (value chain i) (value chain k)) →
      ∃ r ∈ Q, ∀ i ∈ f α.val, Refines o r (value chain i) := by
  letI := generic_extension_zf base.2.1 H base.1 base.2.2.1 base.2.2.2
  let full := h.order_laws_below nonzero b bh pos
  let π := restrictionGraph (P[b.val]) a.val
  have fn : π ∈ P[a.val] ^ P[b.val] := restrictionGraph_function ab
  have mono (p : V) (hp : p ∈ P[b.val]) (q : V) (hq : q ∈ P[b.val]) :=
    restrictionGraph_mono (orders := O) ab hq hp
  have lift := h.restrictionGraph_exact_lift_below nonzero a b ab bh pos
  dsimp only
  intro chain typed descending
  obtain ⟨s,F,guard,onGuard,named,uniform⟩ := residual_chain_guard full.2.1 full.1 base.2.1 base.1 base.2.2.1 base.2.2.2
    fn mono lift α H chain typed descending
  let gi := H.condition guard onGuard
  obtain ⟨D,sub,entries⟩ := selection_weights (Q := P[a.val]) (oq := R[a.val]) (P[b.val]) (topThread a.val) guard F
  obtain ⟨g,gseq,dom,initialEq,tail,support⟩ := residual_thread (widths := widths) (ranks := ranks) a b α ab base gi sub entries
    (fun K kg => ⟨(uniform K kg).1,(uniform K kg).2.1⟩) small
  letI := gseq.1
  have gf : g ∈ range g ^ b.val := dom ▸ IsFunction.mem_function g
  have decides (K : GroundGeneric (P[a.val]) (Refines (R[a.val]))) (kg : K.holds guard) {p : V} (hp : p ∈ P[b.val])
      (yes : check base.2.1 K base.1 (topThread a.val) p ∈ (genericNameModel base.2.1 K base.1).val F) :
      ∃ q, K.holds q ∧ (⟨p,q⟩ₖ : V) ∈ D := by
    let φ := (.mem 0 1 : Formula 2)
    let v := ![checkName (topThread a.val) p,F]
    obtain ⟨t,kt,forced⟩ := (generic_below_truth base.2.1 base.1 K φ v).mp yes
    obtain ⟨q,kq,qt,qg⟩ := K.directed kt kg
    exact ⟨q,kq,(entries p q).mpr ⟨hp,K.condition q kq,qg,fun u hu uq =>
      forced u hu (base.2.1 u hu q (K.condition _ kq) t (K.condition _ kt) uq qt)⟩⟩
  have as_map {G : GroundGeneric (P[b.val]) (Refines (R[b.val]))}
      (x : V) : (x ∈ P[a.val] ∧ ∃ r, G.holds r ∧ Refines (R[a.val]) (value π r) x) ↔
        (x ∈ P[a.val] ∧ ∃ r, G.holds r ∧ Refines (R[a.val]) (r ↾ a.val) x) :=
    and_congr_right fun _ => exists_congr fun r => and_congr_right fun gr => by rw [restrictionGraph_reads (G.condition _ gr)]
  let rowName (i : V) := rankLevyName (P[i]) (R[i]) (topThread i) (value widths i) (value ranks i)
  have allowed (i : V) (hi : i ∈ b.val) (late : i ∉ a.val) : value g i ∈ ℘ (nameEntries (P[i]) (rowName i)) := by
    rw [tail i hi late]
    exact conditionalUnion_allowed (P[i]) (R[i]) (P[a.val]) (R[a.val]) (restrictionGraph (P[i]) a.val)
      (topThread a.val) (rowName i) (residualColumn (topThread a.val) D i)
  have result := h.mixed_thread_lower nonzero ab bh pos gi gf initialEq support sub allowed (fun i ib ai K kg J proj jg activate => by
      have data := uniform J jg
      let row := h.order_laws_below nonzero i (ib.le.trans bh) (fun k hk => pos k (ib.le k hk))
      have active (p : V) (hp : p ∈ P[b.val]) (yes : check base.2.1 J base.1 (topThread a.val) p ∈
          (genericNameModel base.2.1 J base.1).val F) : K.holds (p ↾ i.val) := by
        obtain ⟨q,jq,hit⟩ := decides J jg hp yes
        exact activate p q hit jq (restrictionGraph_reads hp ▸ data.2.2.1 p hp yes)
      have result := h.residual_row_union nonzero ai ib bh pos base row J K proj gi jg sub entries
        ⟨data.1,data.2.1⟩ active (fun p hp q hq sp sq => (data.2.2.2 p hp q hq sp sq).imp
          (fun imp G proj' => imp G (fun x => (proj' x).trans (as_map (G := G) x).symm))
          (fun imp G proj' => imp G (fun x => (proj' x).trans (as_map (G := G) x).symm)))
        (ord _ ib) (room i ib ai K)
      letI := generic_extension_zf row.2.1 K row.1 row.2.2.1 row.2.2.2
      let N := genericNameModel row.2.1 K row.1
      dsimp only
      rw [tail _ ib (not_lt_of_ge ai)]
      refine ⟨(rank_levy_name row.2.1 row.1 row.2.2.1 row.2.2.2 _ _ K).symm ▸ result.1,fun p q hit jq => ?_⟩
      have parts := (entries p q).mp hit
      exact result.2 p parts.1 ((generic_below_truth base.2.1 base.1 J (.mem 0 1 : Formula 2)
        ![checkName (topThread a.val) p,F]).mpr ⟨q,jq,parts.2.2.2⟩))
  have gg : H.holds (value π g) := by rw [restrictionGraph_reads result.1,initialEq]; exact onGuard
  let j := checkEmbedding base.2.1 H base.1 base.2.2.1 base.2.2.2
  refine ⟨j.toEmbedding g,(quotientPoset_reads base.2.1 base.1 H (P[b.val]) π (topThread a.val) _).mpr ⟨g,result.1,gg,rfl⟩,fun k hk => ?_⟩
  have valIn := (mem_of_mem_functions typed (function_value_entry typed hk)).2
  obtain ⟨p,hp,sp,same⟩ := (quotientPoset_reads base.2.1 base.1 H (P[b.val]) π (topThread a.val) _).mp valIn
  rw [same]
  apply (quotient_separative_iff full.2.1 full.1 base.2.1 base.1 H base.2.2.1 base.2.2.2 fn mono lift result.1 hp gg sp).mpr
  intro G proj selected
  have yes : j.toEmbedding p ∈ (genericNameModel base.2.1 H base.1).val F := by
    rw [(uniform H onGuard).2.1,named]
    have hit : value chain k ∈ range chain := mem_range_of_kpair_mem (function_value_entry typed hk)
    exact (congrArg (fun x => x ∈ range chain) same).mp hit
  obtain ⟨q,hq,hit⟩ := decides H onGuard hp yes
  obtain ⟨r,gr,rg,rq,rp⟩ := refine_selected_prefix ab base G H (fun x => (proj x).trans (as_map (G := G) x)) hq
    (restrictionGraph_reads hp ▸ sp) selected
  exact G.weakens gr hp (result.2 p q hit r (G.condition _ gr) rg rq rp)

set_option maxHeartbeats 600000 in
/-- Factor the full extension through a tail that is closed in the
initial extension. The two-step checks agree on every ground set. -/
theorem History.closed_tail_factor_with_names (ab : a ≤ b) (bh : b ≤ height) (γ : Ordinal V)
    (pos : ∀ k ∈ b.val, (∅ : V) ∈ value widths k)
    (full : OrderLaws (P[b.val]) (R[b.val]) (topThread b.val)) (G : GroundGeneric (P[b.val]) (Refines (R[b.val])))
    (ord : ∀ i ∈ b.val, IsOrdinal (value widths i))
    (small : ∀ c ∈ cuts, IsOrdinal c → c ⊆ b.val → ¬c ⊆ a.val → Inaccessible c ∧ γ.val ∈ c ∧ P[a.val] ∈ cumulativeLevel c)
    (room : ∀ α : Ordinal V, α ≤ γ → ∀ (i : Ordinal V) (ib : i < b), a ≤ i →
      let row := h.order_laws_below nonzero i (ib.le.trans bh) (fun k hk => pos k (ib.le k hk))
      ∀ K : GroundGeneric (P[i.val]) (Refines (R[i.val])),
        letI := generic_extension_zf row.2.1 K row.1 row.2.2.1 row.2.2.2
        let j := checkEmbedding row.2.1 K row.1 row.2.2.1 row.2.2.2
        AdmitsUnions (j.map_ordinal _ (ord _ ib)).toOrdinal (j.map_ordinal _ α.ordinal).toOrdinal) :
    letI := generic_extension_zf full.2.1 G full.1 full.2.2.1 full.2.2.2
    ∃ (base : OrderLaws (P[a.val]) (R[a.val]) (topThread a.val)) (H : GroundGeneric (P[a.val]) (Refines (R[a.val]))),
      letI := generic_extension_zf base.2.1 H base.1 base.2.2.1 base.2.2.2
      let j := checkEmbedding base.2.1 H base.1 base.2.2.1 base.2.2.2
      (∀ q, H.holds q ↔ q ∈ P[a.val] ∧ ∃ p, G.holds p ∧ Refines (R[a.val]) (p ↾ a.val) q) ∧
      ∃ Q o one : GenericExtension base.2.1 H base.1, ∃ law : OrderLaws Q o one, ∃ K : GroundGeneric Q (Refines o),
        ∃ e : GenericExtension law.2.1 K law.1 ≃ GenericExtension full.2.1 G full.1,
          (∀ x y, x ∈ y ↔ e x ∈ e y) ∧ ClosedChoice.ClosedThrough Q o (j.map_ordinal γ.val γ.ordinal).toOrdinal ∧
          (∀ x : V, e (check law.2.1 K law.1 one (j.toEmbedding x)) = check full.2.1 G full.1 (topThread b.val) x) ∧
          ∃ F : GenericExtension full.2.1 G full.1,
            (∀ z, z ∈ F ↔ ∃ p, H.holds p ∧ z = check full.2.1 G full.1 (topThread b.val) p) ∧
            ∀ x : V, e (check law.2.1 K law.1 one ((genericNameModel base.2.1 H base.1).val x)) =
              nameValue F (check full.2.1 G full.1 (topThread b.val) x) := by
  let base := h.order_laws_below nonzero a (ab.trans bh) (fun k hk => pos k (ab k hk))
  obtain ⟨H,project⟩ := h.initial_generic_below nonzero a b ab bh pos G
  letI := generic_extension_zf base.2.1 H base.1 base.2.2.1 base.2.2.2
  let π := restrictionGraph (P[b.val]) a.val
  have fn : π ∈ P[a.val] ^ P[b.val] := restrictionGraph_function ab
  have mono (p : V) (hp : p ∈ P[b.val]) (r : V) (hr : r ∈ P[b.val]) := restrictionGraph_mono (orders := O) ab hr hp
  have proj (q : V) : H.holds q ↔ q ∈ P[a.val] ∧ ∃ p, G.holds p ∧ Refines (R[a.val]) (value π p) q :=
    (project q).trans (and_congr_right fun _ => exists_congr fun p => and_congr_right fun gp => by
      rw [restrictionGraph_reads (G.condition _ gp)])
  have weak (p : V) (hp : p ∈ P[b.val]) (q : V) (hq : q ∈ P[a.val]) (pq : Refines (R[a.val]) q (value π p)) :
      ∃ r ∈ P[b.val], Refines (R[b.val]) r p ∧ Refines (R[a.val]) (value π r) q := by
    obtain ⟨r,hr,rp,eq⟩ := h.restrictionGraph_exact_lift_below nonzero a b ab bh pos p hp q hq pq
    exact ⟨r,hr,rp,eq.symm ▸ base.1 q hq⟩
  let j := checkEmbedding base.2.1 H base.1 base.2.2.1 base.2.2.2
  let f := j.toEmbedding
  let Q := quotientPoset base.2.1 base.1 H (P[b.val]) π (topThread a.val)
  let o := f (R[b.val])
  let one := f (topThread b.val)
  have raw : OrderLaws Q o one := quotient_order base.2.1 base.1 H base.2.2.1 base.2.2.2 full.2.1 full.1 G fn proj full.2.2.1 full.2.2.2
  obtain ⟨J,e₁,mem₁,old₁,F,filter,values⟩ := factor_extension_with_names base.2.1 base.1 H base.2.2.1 base.2.2.2 full.2.1 full.1 G full.2.2.1 full.2.2.2 fn mono weak proj
  obtain ⟨K,e₂,mem₂,old₂⟩ := separative_model raw.2.1 raw.1 raw.2.2.1 raw.2.2.2 J
  let law : OrderLaws Q (separativeOrder Q o) one := ⟨separative_refl raw.2.1 raw.1,separative_trans raw.2.1,
    raw.2.2.1,fun p hp => separative_mono raw.2.1 raw.1 hp raw.2.2.1 (raw.2.2.2 p hp)⟩
  let e := e₂.symm.trans e₁
  refine ⟨base,H,project,Q,_,one,law,K,e,?_,?_,?_,F,filter,?_⟩
  · intro x y
    have back := (mem₂ (e₂.symm x) (e₂.symm y)).symm
    have same := congrArg₂ (fun u v => u ∈ v) (e₂.apply_symm_apply x) (e₂.apply_symm_apply y)
    exact (Iff.of_eq same.symm).trans (back.trans (mem₁ _ _))
  · intro p hp β le s typed chain
    obtain ⟨α,same⟩ := generic_ordinal_is_ground base.2.1 base.1 base.2.2.1 base.2.2.2 H β.val β.ordinal
    have low : α ≤ γ := by
      intro x hx
      exact (j.mem_iff _ _).mp (le (f x) (same.symm ▸ (j.mem_iff _ _).mpr hx))
    by_cases empty : β.val = ∅
    · exact ⟨p,hp,law.1 p hp,fun k hk => (not_mem_empty (empty ▸ hk)).elim⟩
    obtain ⟨k,hk⟩ := (ne_empty_iff_isNonempty.mp empty).nonempty
    obtain ⟨r,hr,bound⟩ := h.residual_sequence_bound nonzero ab bh α pos base H ord
      (fun c hc oc cb ca => by
        obtain ⟨big,gc,sz⟩ := small c hc oc cb ca
        exact ⟨big,show α < oc.toOrdinal from lt_of_le_of_lt low (show γ < oc.toOrdinal from gc),sz⟩)
      (room α low) s (same ▸ typed) (fun n hn => (chain n (same.symm ▸ hn)).2)
    have atK := (mem_of_mem_functions typed (function_value_entry typed hk)).2
    exact ⟨r,hr,law.2.1 r hr _ atK p hp (bound k (same ▸ hk)) (chain k hk).1,fun t ht => bound t (same ▸ ht)⟩
  · intro x
    exact (congrArg e₁ ((congrArg e₂.symm (old₂ (f x)).symm).trans (e₂.symm_apply_apply _))).trans (old₁ x)
  · intro x
    let N := genericNameModel base.2.1 H base.1
    exact (congrArg e₁ ((congrArg e₂.symm (old₂ (N.val x)).symm).trans (e₂.symm_apply_apply _))).trans (values x)

theorem History.closed_tail_factor (ab : a ≤ b) (bh : b ≤ height) (γ : Ordinal V)
    (pos : ∀ k ∈ b.val, (∅ : V) ∈ value widths k)
    (full : OrderLaws (P[b.val]) (R[b.val]) (topThread b.val)) (G : GroundGeneric (P[b.val]) (Refines (R[b.val])))
    (ord : ∀ i ∈ b.val, IsOrdinal (value widths i))
    (small : ∀ c ∈ cuts, IsOrdinal c → c ⊆ b.val → ¬c ⊆ a.val → Inaccessible c ∧ γ.val ∈ c ∧ P[a.val] ∈ cumulativeLevel c)
    (room : ∀ α : Ordinal V, α ≤ γ → ∀ (i : Ordinal V) (ib : i < b), a ≤ i →
      let row := h.order_laws_below nonzero i (ib.le.trans bh) (fun k hk => pos k (ib.le k hk))
      ∀ K : GroundGeneric (P[i.val]) (Refines (R[i.val])),
        letI := generic_extension_zf row.2.1 K row.1 row.2.2.1 row.2.2.2
        let j := checkEmbedding row.2.1 K row.1 row.2.2.1 row.2.2.2
        AdmitsUnions (j.map_ordinal _ (ord _ ib)).toOrdinal (j.map_ordinal _ α.ordinal).toOrdinal) :
    ∃ (base : OrderLaws (P[a.val]) (R[a.val]) (topThread a.val)) (H : GroundGeneric (P[a.val]) (Refines (R[a.val]))),
      letI := generic_extension_zf base.2.1 H base.1 base.2.2.1 base.2.2.2
      let j := checkEmbedding base.2.1 H base.1 base.2.2.1 base.2.2.2
      ∃ Q o one : GenericExtension base.2.1 H base.1, ∃ law : OrderLaws Q o one, ∃ K : GroundGeneric Q (Refines o),
        ∃ e : GenericExtension law.2.1 K law.1 ≃ GenericExtension full.2.1 G full.1,
          (∀ x y, x ∈ y ↔ e x ∈ e y) ∧ ClosedChoice.ClosedThrough Q o (j.map_ordinal γ.val γ.ordinal).toOrdinal ∧
          ∀ x : V, e (check law.2.1 K law.1 one (j.toEmbedding x)) = check full.2.1 G full.1 (topThread b.val) x := by
  obtain ⟨base,H,_,Q,o,one,laws,K,e,edges,close,checks,_⟩ :=
    h.closed_tail_factor_with_names nonzero ab bh γ pos full G ord small room
  exact ⟨base,H,Q,o,one,laws,K,e,edges,close,checks⟩

end OpenTuring.SetTheory.Forcing.Iteration
