module
public import OpenTuring.Theory.I0.Iteration.Forcing.Rank.IterationSuccessor
public import OpenTuring.SetTheory.Forcing.Rank.SuccessorModel

public section

open OpenTuring.OmegaInterpretation
namespace OpenTuring.SetTheory.Forcing.Iteration
open OpenTuring.Theory.I0.Iteration
open OpenTuring.SetTheory (MembershipEndEmbedding)
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Rank (cumulativeLevel)
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] [Countable V]
variable {cuts widths ranks : V} {height : Ordinal V}
variable (h : History cuts widths ranks height.val) (nonzero : (∅ : V) ∉ cuts)
variable (width : ∀ i ∈ height.val, (∅ : V) ∈ value widths i)
local notation "S" => posets h.graph
local notation "O" => orders h.graph
local notation "P[" i "]" => limitPoset S cuts i
local notation "R[" i "]" => limitOrder S O cuts i

/-- A successor of the internally coded iteration has exactly the model
obtained by forcing over its restricted generic with the collapse at the
prescribed width and rank. The comparison fixes every ground check. -/
theorem History.successor_extension_below (i : Ordinal V) (hi : i.succ ≤ height) (cut : i.succ.val ∉ cuts)
    (positive : ∀ k ∈ i.succ.val, (∅ : V) ∈ value widths k)
    (G : GroundGeneric (P[i.succ.val]) (Refines (R[i.succ.val]))) :
    have base := h.order_laws_below nonzero i ((le_of_lt i.lt_succ).trans hi) (fun k hk => positive k (i.lt_succ.le k hk))
    have full := h.order_laws_below nonzero i.succ hi positive
    ∃ H : GroundGeneric (P[i.val]) (Refines (R[i.val])),
      letI := generic_extension_zf base.2.1 H base.1 base.2.2.1 base.2.2.2
      let f := check base.2.1 H base.1 (topThread i.val)
      let C := levy (f (value widths i.val)) (cumulativeLevel (f (value ranks i.val)))
      (∀ u, H.holds u ↔ u ∈ P[i.val] ∧ ∃ p, G.holds p ∧ Refines (R[i.val]) (p ↾ i.val) u) ∧
      ∃ K : GroundGeneric C (Refines (extensionOrder C)),
        ∃ e : GenericExtension full.2.1 G full.1 ≃ GenericExtension (extensionOrder_trans C) K (extensionOrder_refl C),
          (∀ a b, a ∈ b ↔ e a ∈ e b) ∧ ∀ x : V,
            e (check full.2.1 G full.1 (topThread i.succ.val) x) =
              check (extensionOrder_trans C) K (extensionOrder_refl C) ∅ (f x) := by
  have before := lt_of_lt_of_le i.lt_succ hi
  have base := h.order_laws_below nonzero i (le_of_lt before) (fun k hk => positive k (i.lt_succ.le k hk))
  have full := h.order_laws_below nonzero i.succ hi positive
  let A := rankLevyName (P[i.val]) (R[i.val]) (topThread i.val) (value widths i.val) (value ranks i.val)
  have named := rank_levy_name base.2.1 base.1 base.2.2.1 base.2.2.2 (value widths i.val) (value ranks i.val)
  have emptyIn (H : GroundGeneric (P[i.val]) (Refines (R[i.val]))) :
      letI := generic_extension_zf base.2.1 H base.1 base.2.2.1 base.2.2.2
      (∅ : GenericExtension base.2.1 H base.1) ∈ (genericNameModel base.2.1 H base.1).val A := by
    letI := generic_extension_zf base.2.1 H base.1 base.2.2.1 base.2.2.2
    let j := checkEmbedding base.2.1 H base.1 base.2.2.1 base.2.2.2
    rw [named H]
    exact levy_empty (j.map_empty ▸ (j.mem_iff _ _).mpr (positive i.val i.lt_succ))
  have laws := successor_order_laws base.2.1 base.1 base.2.2.1 base.2.2.2 emptyIn
  obtain ⟨f,fn,reads,onto,_,reflects⟩ := h.successor_iso_below nonzero i before cut (fun k hk => positive k (i.lt_succ.le k hk))
  have ps : value S i.val = successorPoset (P[i.val]) (R[i.val]) A := by rw [h.poset_at before]; simp only [stageAt,kpair.π₁_kpair]; rfl
  have os : value O i.val = successorOrder (P[i.val]) (R[i.val]) A := by rw [h.order_at before]; simp only [stageAt,kpair.π₂_kpair]; rfl
  rw [ps] at fn onto
  rw [os] at reflects
  obtain ⟨J,selectJ,e₁,mem₁,chk₁⟩ := orderIso_extensions G fn reflects full.2.1 full.1 full.2.2.1 full.2.2.2
    laws.2.1 laws.1 laws.2.2.1 laws.2.2.2 onto
  obtain ⟨H,raw⟩ := h.initial_generic_below nonzero i i.succ (le_of_lt i.lt_succ) hi positive G
  have projected (q : V) : H.holds q ↔ q ∈ P[i.val] ∧ ∃ u, J.holds u ∧ Refines (R[i.val]) (kpair.π₁ u) q := by
    apply (raw q).trans (and_congr_right fun _ => ?_)
    have left (p : V) (hp : G.holds p) : kpair.π₁ (value f p) = p ↾ i.val := by
      rw [reads p (G.condition _ hp),coordinate,kpair.π₁_kpair]
    constructor
    · rintro ⟨p,hp,rel⟩
      exact ⟨value f p,(selectJ _).mpr ⟨p,hp,rfl⟩,(left p hp).symm ▸ rel⟩
    · rintro ⟨u,hu,rel⟩
      obtain ⟨p,hp,rfl⟩ := (selectJ u).mp hu
      exact ⟨p,hp,left p hp ▸ rel⟩
  letI := generic_extension_zf base.2.1 H base.1 base.2.2.1 base.2.2.2
  obtain ⟨K,e₂,mem₂,chk₂⟩ := _root_.OpenTuring.SetTheory.Forcing.successor_extension base.2.1 base.1
    base.2.2.1 base.2.2.2 emptyIn J H projected
  refine ⟨H,raw,?_⟩
  rw [← named H]
  exact ⟨K,e₁.trans e₂,fun a b => (mem₁ a b).trans (mem₂ _ _),fun x => (congrArg e₂ (chk₁ x)).trans (chk₂ x)⟩

end OpenTuring.SetTheory.Forcing.Iteration
