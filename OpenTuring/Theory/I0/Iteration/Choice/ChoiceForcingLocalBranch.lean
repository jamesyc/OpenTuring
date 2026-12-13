module
public import OpenTuring.Theory.I0.Iteration.Choice.ChoiceForcingLevyBoost
public import OpenTuring.Theory.I0.Iteration.Choice.ChoiceForcingLevyProjection
public import OpenTuring.Theory.I0.Iteration.Choice.ChoiceForcingMatchedLevy
public import OpenTuring.Theory.I0.Iteration.Choice.ChoiceForcingStageEmbedding

public section

open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory.Graphs (function_value_entry)

open OpenTuring.SetTheory.Rank (SuccClosed)

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.SetTheory.Forcing.RankForcing
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Coding.AssignmentCode (Domain)
open OpenTuring.FirstOrder.MembershipFragment (Formula)
open OpenTuring.SetTheory.Rank (cumulativeLevel cumulativeLevel_mono)
open OpenTuring.SetTheory.Coding.SetAssignments (at_iff_mem_kpair)
open OpenTuring.Theory.I0.Iteration OpenTuring.SetTheory.RankStage OpenTuring.SetTheory.RankStatement OpenTuring.SetTheory.OrdinalChoice OpenTuring.SetTheory.Graphs

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
local notation "Pt" => Domain (fun x y : V => x ∈ y)

private theorem project_matched {γ : Ordinal V} (reg : RegularLength γ.val) (naturals : (ω : V) ⊆ γ.val)
    (dc : ∀ α : Ordinal V, α < γ → HistoryChoice α.val) {X Y P Q R S : V} (sub : X ⊆ Y)
    (big : P = levy γ.val Y) (small : Q = levy γ.val X) (bigO : R = extensionOrder P) (smallO : S = extensionOrder Q)
    (G : GroundGeneric P (Refines R)) : ∃ H : GroundGeneric Q (Refines S), ∀ p, H.holds p → G.holds p := by
  subst R S P Q
  obtain ⟨H,law⟩ := levy_project_generic reg naturals dc sub G
  exact ⟨H,fun p h => ((law p).mp h).2⟩

/-- Every rule and state space named in the target pool of a reflecting
rank collapse has a branch of the checked length. The generic filter
on the reflected poset is the restriction of the given target generic. -/
theorem local_levy_branch (D : Stage V) (γ δ τ : Ordinal V)
    (poset : D.conditions.val = levy γ.val (cumulativeLevel δ.val))
    (order : D.order.val = extensionOrder D.conditions.val)
    (shape : D.names.val = cumulativeLevel τ.val) (large : γ < τ) (tc : SuccClosed τ) (room : τ < D.height)
    (forcing : D.conditions.val ∈ D.names.val)
    (capture : ∀ x ∈ cumulativeLevel D.height.val, CapturesRank γ.val δ.val D.height.val x)
    (cl : SuccClosed γ) (regular : RegularLength γ.val) (naturals : (ω : V) ⊆ γ.val)
    (dc : ∀ α : Ordinal V, α < γ → HistoryChoice α.val)
    (dt : (∅ : V) ∈ D.conditions.val) (top : ∀ p ∈ D.conditions.val, Refines D.order.val p ∅)
    (A R : D.Name) :
    letI := generic_extension_zf D.trans D.generic D.refl dt top
    let Y := (D.eval A).val
    let rule := (D.eval R).val
    let κ := check D.trans D.generic D.refl ∅ γ.val
    IsNonempty Y → (∀ i ∈ κ, ∀ f ∈ Y ^ i, ∃ y ∈ Y, OpenTuring.SetTheory.Coding.AssignmentCode.At (· ∈ ·) rule f y) →
      ∃ s ∈ Y ^ κ, ∀ i ∈ κ, ∀ y, OpenTuring.SetTheory.Coding.AssignmentCode.At (· ∈ ·) s i y →
        OpenTuring.SetTheory.Coding.AssignmentCode.At (· ∈ ·) rule (s ↾ i) y := by
  let params := [τ.val,D.conditions.val,D.order.val,A.val,R.val]
  have an := (D.includeName A).property
  have rn := (D.includeName R).property
  have ti := OpenTuring.SetTheory.Rank.ordinal_subset_level D.height _ room
  have fits (x : V) (hx : x ∈ params) : x ∈ cumulativeLevel D.height.val := by
    simp only [params,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact ti
    · exact D.conditions.property
    · exact D.order.property
    · exact an
    · exact rn
  obtain ⟨b₀,μ₀,e,bo,mo,low,mb,bd,fn,pres,move,fixed,pre⟩ :=
    finite_rank_capture D.height D.closed capture τ.val ti params fits
  let b := bo.toOrdinal
  let μ := mo.toOrdinal
  let B := cumulativeLevel b.val
  have bc := reflected_height_closed b D.height D.closed pres
  let j (p : Pt B) : D.Point := ⟨value e p.val,(mem_of_mem_functions fn (function_value_entry fn p.property)).2⟩
  have elem {n : Nat} (φ : Formula n) (v : Fin n → Pt B) :=
    formula_eval_of_coded_map pres φ v (j ∘ v) (fun i => (at_iff_mem_kpair _ _ _).mpr (function_value_entry fn (v i).property))
  have member (p q : Pt B) : p.val ∈ q.val ↔ (j p).val ∈ (j q).val := elem (.mem 0 1 : OpenTuring.FirstOrder.MembershipFragment.Formula 2) ![p,q]
  have liftParam (x : V) (hx : x ∈ params) : ∃ p : Pt B, (j p).val = x := by
    obtain ⟨p,hp,h⟩ := pre x hx
    exact ⟨⟨p,hp⟩,h⟩
  obtain ⟨t,jt⟩ := liftParam τ.val (by simp [params])
  obtain ⟨P,jp⟩ := liftParam D.conditions.val (by simp [params])
  obtain ⟨o,jo⟩ := liftParam D.order.val (by simp [params])
  obtain ⟨a,ja⟩ := liftParam A.val (by simp [params])
  obtain ⟨r,jr⟩ := liftParam R.val (by simp [params])
  have targetOrd : IsOrdinal (j t).val := jt.symm ▸ τ.ordinal
  have tOrd :=  (rank_map_ordinal (OpenTuring.SetTheory.Rank.level_transitive b) (OpenTuring.SetTheory.Rank.level_transitive D.height) j elem t).mpr targetOrd
  let σ := tOrd.toOrdinal
  have sb : σ < b := (OpenTuring.SetTheory.Rank.ordinal_mem_level_iff σ b).mp t.property
  have γb : γ < b := lt_trans (show γ < μ from low) (show μ < b from mb)
  let width : Pt B := ⟨γ.val,OpenTuring.SetTheory.Rank.ordinal_subset_level b _ γb⟩
  have widthEq : (j width).val = γ.val := fixed _ (OpenTuring.SetTheory.Rank.ordinal_subset_level μ _ low)
  have smallPos := matched_rank_levy b D.height μ δ bc D.closed mb j elem width P o move widthEq
    (jp.trans poset) (jo.trans (order.trans (congrArg extensionOrder jp.symm)))
  let pool : Pt B := ⟨cumulativeLevel σ.val,OpenTuring.SetTheory.Rank.level_in_level b sb⟩
  have names : (j pool).val = D.names.val := (rank_map_level b D.height bc j elem σ sb).trans ((congrArg cumulativeLevel jt).trans shape.symm)
  have μδ : μ < δ := lt_trans (show μ < b from mb) (show b < δ from bd)
  obtain ⟨H,restricts⟩ := project_matched regular naturals dc (cumulativeLevel_mono μδ.le)
    poset smallPos.1 order smallPos.2 D.generic
  have trans := smallPos.2.symm ▸ extensionOrder_trans P.val
  have refl := smallPos.2.symm ▸ extensionOrder_refl P.val
  let C : Stage V := ⟨b,bc,pool,P,o,OpenTuring.SetTheory.Rank.level_transitive σ,trans,H,refl⟩
  have criticalRegular := reflected_critical_regular b D.height μ bc mb fn pres (move.symm ▸ μδ) fixed
  have one : (1 : V) ∈ μ.val := mo.toIsTransitive.transitive _ low _ (naturals _ (by simp))
  have μc := regular_length_succ_closed μ one criticalRegular
  have condFixed (p : V) (hp : p ∈ P.val) : value e p = p :=
    fixed _ (levy_condition_in_critical_rank γ μ low μc criticalRegular (smallPos.1 ▸ hp))
  obtain ⟨J,acts⟩ := embedding_of_restricted_generic C D fn pres names jp jo condFixed restricts
  obtain ⟨aa,aaEq⟩ := name_of_captured_parameter J a A ((acts a).trans ja)
  obtain ⟨rr,rrEq⟩ := name_of_captured_parameter J r R ((acts r).trans jr)
  let g := e ↾ C.names.val
  have atPool (p : C.Name) : (⟨p.val,(J.mapName p).val⟩ₖ : V) ∈ g := by
    apply kpair_mem_restrict_iff.mpr
    exact ⟨(acts (C.includeName p)).symm ▸ function_value_entry fn (C.includeName p).property,p.property⟩
  have gf : g ∈ D.names.val ^ C.names.val := by
    apply mem_function.intro
    · intro z hz
      obtain ⟨hit,x,hx,y,rfl⟩ := mem_restrict_iff.mp hz
      let p : C.Name := ⟨x,hx⟩
      letI := IsFunction.of_mem fn
      have same := (acts (C.includeName p)).trans (value_of_entry hit)
      exact mem_prod_iff.mpr ⟨x,hx,y,same ▸ (J.mapName p).property,rfl⟩
    · intro x hx
      let p : C.Name := ⟨x,hx⟩
      refine ⟨_,atPool p,fun y hy => ?_⟩
      letI := IsFunction.of_mem fn
      exact (value_of_entry (kpair_mem_restrict_iff.mp hy).1).symm.trans (acts (C.includeName p)).symm
  letI := IsFunction.of_mem gf
  have chart (p : C.Name) : value g p.val = (J.mapName p).val := value_of_entry (atPool p)
  have ct : (∅ : V) ∈ C.conditions.val := smallPos.1.symm ▸ levy_empty (naturals _ zero_mem_ω)
  have ctop (p : V) (hp : p ∈ C.conditions.val) : Refines C.order.val p ∅ := by
    change Refines o.val p ∅
    rw [smallPos.2]
    exact extensionOrder_iff.mpr ⟨hp,ct,empty_subset _⟩
  have reserve := reflected_ordinal_closed (OpenTuring.SetTheory.Rank.level_transitive b) (OpenTuring.SetTheory.Rank.level_transitive D.height) j elem t tOrd targetOrd (by
    have eq : targetOrd.toOrdinal = τ := Ordinal.ext jt
    exact eq.symm ▸ tc)
  have γσ : γ < σ := (member width t).mpr (by rw [widthEq,jt]; exact large)
  have inner : C.conditions.val ∈ C.names.val := (member P pool).mpr (by rw [jp,names]; exact forcing)
  have keep (p : C.Point) (hp : p.val ∈ cumulativeLevel γ.val) := (acts p).trans (fixed _ (cumulativeLevel_mono (show γ ≤ μ from le_of_lt low) _ hp))
  have cardinal (α : V) (hα : α ∈ γ.val) : ¬∃ f ∈ γ.val ^ α, range f = γ.val := by
    rintro ⟨f,ff,onto⟩
    obtain ⟨β,hβ,sub⟩ := regular α hα f ff
    exact mem_irrefl β (sub _ (onto.symm ▸ hβ))
  have result := J.levy_branch_for_captured_rule ct ctop dt top poset order cl regular (naturals _ zero_mem_ω)
    cardinal dc (OpenTuring.SetTheory.Rank.level_in_level δ (lt_trans sb (show b < δ from bd))) rfl γσ reserve inner keep gf chart aa rr
  simpa only [aaEq,rrEq] using result

end OpenTuring.SetTheory.Forcing.RankForcing
