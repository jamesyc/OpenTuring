module
public import OpenTuring.Theory.I0.Iteration.Choice.ChoiceForcingRankQuotient
public import OpenTuring.Theory.I0.Iteration.Choice.ChoiceForcingWidthRegularTail

public section


open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Classes (TransitiveClass)
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.SetTheory.Forcing.RankForcing
open OpenTuring.Theory.I0.Iteration
open OpenTuring.SetTheory (MembershipEndEmbedding)
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Coding.AssignmentCode (At)
open OpenTuring.SetTheory.Coding.SetAssignments (at_iff_mem_kpair)
open OpenTuring.SetTheory.Rank (cumulativeLevel)
open RankGround OpenTuring.SetTheory.RankStage OpenTuring.SetTheory.RelativeHierarchy OpenTuring.SetTheory.OrdinalChoice OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.MembershipEndEmbedding
attribute [local instance] OpenTuring.Theory.I0.Iteration.stageSetStructure
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Rule entries outside the set of short histories on a bounded
carrier can be discarded. Thus short DC in a transitive rank supplies
ambient short DC on each carrier belonging to that rank. -/
theorem rank_history_choice_on (height : Ordinal V) [Nonempty (Points height)]
    [(Points height)↓[ℒₛₑₜ] ⊧* 𝗭𝗙] (closed : OpenTuring.SetTheory.Rank.SuccClosed height)
    (κ : Ordinal (Points height)) (Y : Points height) (dc : HistoryChoice κ.val) :
    HistoryChoiceOn κ.val.val Y.val := by
  let U (x : V) := x ∈ cumulativeLevel height.val
  letI : TransitiveClass U := ⟨fun {_ _} hx hy => (OpenTuring.SetTheory.Rank.level_transitive height).transitive _ hx _ hy,by unfold U; definability⟩
  letI : Nonempty (Subtype U) := inferInstanceAs (Nonempty (Points height))
  letI : (Subtype U)↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := inferInstanceAs ((Points height)↓[ℒₛₑₜ] ⊧* 𝗭𝗙)
  let e := rankInclusion height
  intro r populated total
  let H := historySpace κ.val.val Y.val
  have pair := product_in_limit height closed κ.val.property Y.property
  have power := RankGround.power_small height closed ⟨_,pair⟩
  have histories : H ⊆ ℘ (κ.val.val ×ˢ Y.val) := by
    intro p hp
    obtain ⟨a,ha,fn⟩ := mem_historySpace.mp hp
    have sub := (e.map_ordinal _ κ.ordinal).toIsTransitive.transitive _ ha
    exact mem_power_iff.mpr fun z hz => by
      obtain ⟨i,hi,x,hx,rfl⟩ := mem_prod_iff.mp (subset_prod_of_mem_function fn z hz)
      exact mem_prod_iff.mpr ⟨i,sub i hi,x,hx,rfl⟩
  have hSmall := RankGround.subset_small height power histories
  let R := r ∩ (H ×ˢ Y.val)
  let rule : Points height := ⟨R,RankGround.subset_small height
    (product_in_limit height closed hSmall Y.property) (fun p hp => (mem_inter_iff.mp hp).2)⟩
  have seen {f : V} (hf : f ∈ H) {y : V} (hy : y ∈ Y.val) :
      At (· ∈ ·) R f y ↔ At (· ∈ ·) r f y := by
    rw [at_iff_mem_kpair,at_iff_mem_kpair]
    change (⟨f,y⟩ₖ : V) ∈ r ∩ (H ×ˢ Y.val) ↔ _
    rw [mem_inter_iff]
    exact ⟨And.left,fun hit => ⟨hit,mem_prod_iff.mpr ⟨f,hf,y,hy,rfl⟩⟩⟩
  obtain ⟨x,hx⟩ := populated.nonempty
  have pop : IsNonempty Y := ⟨⟨x,(OpenTuring.SetTheory.Rank.level_transitive height).transitive _ Y.property _ hx⟩,hx⟩
  have serial (i : Points height) (hi : i ∈ κ.val) (f : Points height) (ff : f ∈ Y ^ i) :
      ∃ y ∈ Y, At (· ∈ ·) rule f y := by
    have gf := (class_function_iff (P := U) f i Y).mp ff
    obtain ⟨y,hy,move⟩ := total i.val hi f.val gf
    let z : Points height := ⟨y,(OpenTuring.SetTheory.Rank.level_transitive height).transitive _ Y.property _ hy⟩
    exact ⟨z,hy,(class_at_iff (P := U) rule f z).mpr
      ((seen (mem_historySpace.mpr ⟨i.val,hi,gf⟩) hy).mpr move)⟩
  obtain ⟨g,gf,branch⟩ := dc Y rule pop serial
  have full := (class_function_iff (P := U) g κ.val Y).mp gf
  refine ⟨g.val,full,fun i hi y hit => ?_⟩
  let idx : Points height := ⟨i,(OpenTuring.SetTheory.Rank.level_transitive height).transitive _ κ.val.property _ hi⟩
  have hy := (mem_of_mem_functions full ((at_iff_mem_kpair _ _ _).mp hit)).2
  let z : Points height := ⟨y,(OpenTuring.SetTheory.Rank.level_transitive height).transitive _ Y.property _ hy⟩
  have internal := (class_at_iff (P := U) g idx z).mpr hit
  have raw := (class_at_iff (P := U) rule (g ↾ idx) z).mp (branch idx hi z internal)
  rw [class_restrict_val (P := U) gf idx] at raw
  exact (at_iff_mem_kpair _ _ _).mpr (mem_inter_iff.mp ((at_iff_mem_kpair _ _ _).mp raw)).1

theorem zf_of_membership_equiv {M : Type} [SetStructure M] [Nonempty M] (e : V ≃ M)
    (edges : ∀ x y, x ∈ y ↔ e x ∈ e y) :
    M↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := by
  constructor
  intro σ hσ
  have known := Theory.models V 𝗭𝗙 hσ
  let args : Fin 0 → V := ![]
  let φ := OpenTuring.FirstOrder.MembershipFragment.lower σ id Empty.elim
  have left : φ.eval (· ∈ ·) args ↔ σ.Evalb args := by
    simpa only [φ,Semiformula.Evalb.eq_1,Function.comp_id,Empty.eq_elim] using
      OpenTuring.FirstOrder.MembershipFragment.lower_eval σ id Empty.elim args
  have right : φ.eval (· ∈ ·) (e ∘ args) ↔ σ.Evalb (e ∘ args) := by
    simpa only [φ,Semiformula.Evalb.eq_1,Function.comp_id,Empty.eq_elim] using
      OpenTuring.FirstOrder.MembershipFragment.lower_eval σ id Empty.elim (e ∘ args)
  have moved := right.mp ((OpenTuring.FirstOrder.MembershipFragment.Formula.eval_equiv e (· ∈ ·) (· ∈ ·) edges φ args).mp
    (left.mpr ((models_iff).mp known)))
  have same : e ∘ args = (![] : Fin 0 → M) := Subsingleton.elim _ _
  rw [same] at moved
  exact (models_iff).mpr moved

/-- In the early outer extension, the lower carriers used by inverse
reflection inherit each length of choice verified for its rank model. -/
theorem early_generic_carrier_choice (height : Ordinal V) [Nonempty (Points height)]
    [(Points height)↓[ℒₛₑₜ] ⊧* 𝗭𝗙] (closed : OpenTuring.SetTheory.Rank.SuccClosed height)
    {Q o one : Points height} (laws : Iteration.OrderLaws Q o one) (G : GroundGeneric ((rankInclusion height).toEmbedding Q) (Refines ((rankInclusion height).toEmbedding o)))
    (supply : ∀ b ∈ height.val, ∃ μ : Ordinal V, b ∈ μ.val ∧ μ < height ∧
      OpenTuring.SetTheory.Rank.SuccClosed μ ∧ RegularLength μ.val ∧ Q.val ∈ cumulativeLevel μ.val)
    (κ : Ordinal (Points height)) :
    let inc := rankInclusion height
    let H := inc.restrictGeneric G
    let big := inc.map_order_laws laws
    letI := generic_extension_zf laws.2.1 H laws.1 laws.2.2.1 laws.2.2.2
    letI := generic_extension_zf big.2.1 G big.1 big.2.2.1 big.2.2.2
    let c := checkEmbedding big.2.1 G big.1 big.2.2.1 big.2.2.2
    let h := (c.map_ordinal height.val height.ordinal).toOrdinal
    HistoryChoice (check laws.2.1 H laws.1 one κ.val) →
      ∀ δ : Ordinal (GenericExtension big.2.1 G big.1), δ < h →
        HistoryChoiceOn (c.toEmbedding κ.val.val) (℘ (cumulativeLevel δ.val)) := by
  let inc := rankInclusion height
  let H := inc.restrictGeneric G
  let big := inc.map_order_laws laws
  letI := generic_extension_zf laws.2.1 H laws.1 laws.2.2.1 laws.2.2.2
  letI := generic_extension_zf big.2.1 G big.1 big.2.2.1 big.2.2.2
  let c := checkEmbedding big.2.1 G big.1 big.2.2.1 big.2.2.2
  let h := (c.map_ordinal height.val height.ordinal).toOrdinal
  change HistoryChoice (check laws.2.1 H laws.1 one κ.val) →
    ∀ δ : Ordinal (GenericExtension big.2.1 G big.1), δ < h →
      HistoryChoiceOn (c.toEmbedding κ.val.val) (℘ (cumulativeLevel δ.val))
  intro dc δ dh
  obtain ⟨E,edges,checks,_⟩ := rank_quotient_equiv_from_outer height laws G supply
  letI : Nonempty (Points h) := ⟨E (check laws.2.1 H laws.1 one κ.val)⟩
  letI : (Points h)↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := zf_of_membership_equiv E edges
  have hClosed : OpenTuring.SetTheory.Rank.SuccClosed h := by
    intro a ah
    obtain ⟨b,bh,eq⟩ := (c.mem_image_iff a.val height.val).mp (Ordinal.lt_def.mp ah)
    let β := (height.ordinal.of_mem bh).toOrdinal
    have moved := (c.mem_iff β.succ.val height.val).mpr (closed β bh)
    apply Ordinal.lt_def.mpr
    change SetTheory.succ a.val ∈ c.toEmbedding height.val
    rw [eq,← c.map_succ]
    exact moved
  let U (x : GenericExtension big.2.1 G big.1) := x ∈ cumulativeLevel h.val
  letI : TransitiveClass U := ⟨fun {_ _} hx hy => (OpenTuring.SetTheory.Rank.level_transitive h).transitive _ hx _ hy,by unfold U; definability⟩
  letI : Nonempty (Subtype U) := inferInstanceAs (Nonempty (Points h))
  letI : (Subtype U)↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := inferInstanceAs ((Points h)↓[ℒₛₑₜ] ⊧* 𝗭𝗙)
  let a := E (check laws.2.1 H laws.1 one κ.val)
  have rawOrd : IsOrdinal a.val := by
    change IsOrdinal (E (check laws.2.1 H laws.1 one κ.val)).val
    rw [checks]
    exact c.map_ordinal _ (inc.map_ordinal _ κ.ordinal)
  let α := ((TransitiveClass.ordinal_iff (P := U) a).mpr rawOrd).toOrdinal
  have small : ℘ (cumulativeLevel δ.val) ∈ cumulativeLevel h.val :=
    RankGround.power_small h hClosed ⟨_,OpenTuring.SetTheory.Rank.level_in_level h (Ordinal.lt_def.mp dh)⟩
  have choice : HistoryChoice a := (history_choice_equiv E edges _).mp dc
  have lifted := rank_history_choice_on h hClosed α ⟨_,small⟩ choice
  change HistoryChoiceOn (E (check laws.2.1 H laws.1 one κ.val)).val (℘ (cumulativeLevel δ.val)) at lifted
  rw [checks] at lifted
  exact lifted

/-- A function from a shorter ordinal to a width has a bounded graph,
so rank restriction preserves the full regularity test. -/
theorem rank_regular_length_iff (height : Ordinal V) [Nonempty (Points height)]
    [(Points height)↓[ℒₛₑₜ] ⊧* 𝗭𝗙] (θ : Points height) :
    RegularLength θ ↔ RegularLength θ.val := by
  let U (z : V) := z ∈ cumulativeLevel height.val
  letI : TransitiveClass U := ⟨fun {_ _} hx hy => (OpenTuring.SetTheory.Rank.level_transitive height).transitive _ hx _ hy,by unfold U; definability⟩
  letI : Nonempty (Subtype U) := inferInstanceAs (Nonempty (Points height))
  letI : (Subtype U)↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := inferInstanceAs ((Points height)↓[ℒₛₑₜ] ⊧* 𝗭𝗙)
  let e := rankInclusion height
  let tr := OpenTuring.SetTheory.Rank.level_transitive height
  constructor
  · intro regular a ha g gf
    let α : Points height := ⟨a,tr.transitive _ θ.property _ ha⟩
    let box := α ×ˢ θ
    have eq : box.val = a ×ˢ θ.val := e.map_product α θ
    let f : Points height := ⟨g,RankGround.subset_small height box.property (eq.symm ▸ subset_prod_of_mem_function gf)⟩
    have ff := (class_function_iff (P := U) f α θ).mpr gf
    obtain ⟨b,hb,bound⟩ := regular α ha f ff
    have values := (TransitiveClass.subset_iff (P := U) (range f) b).mp bound
    have rEq : (range f).val = range g := class_range_val (P := U) f
    exact ⟨b.val,hb,rEq ▸ values⟩
  · intro regular a ha g gf
    have ff := (class_function_iff (P := U) g a θ).mp gf
    obtain ⟨b,hb,bound⟩ := regular a.val ha g.val ff
    let β : Points height := ⟨b,tr.transitive _ θ.property _ hb⟩
    have rEq : (range g).val = range g.val := class_range_val (P := U) g
    exact ⟨β,hb,(TransitiveClass.subset_iff (P := U) (range g) β).mpr (rEq.symm ▸ bound)⟩

theorem early_generic_width_regular (height : Ordinal V) [Nonempty (Points height)]
    [(Points height)↓[ℒₛₑₜ] ⊧* 𝗭𝗙] {Q o one : Points height}
    (laws : Iteration.OrderLaws Q o one)
    (G : GroundGeneric ((rankInclusion height).toEmbedding Q) (Refines ((rankInclusion height).toEmbedding o)))
    (supply : ∀ b ∈ height.val, ∃ μ : Ordinal V, b ∈ μ.val ∧ μ < height ∧
      OpenTuring.SetTheory.Rank.SuccClosed μ ∧ RegularLength μ.val ∧ Q.val ∈ cumulativeLevel μ.val)
    (θ : Points height) :
    let e := rankInclusion height
    let H := e.restrictGeneric G
    let big := e.map_order_laws laws
    letI := generic_extension_zf laws.2.1 H laws.1 laws.2.2.1 laws.2.2.2
    letI := generic_extension_zf big.2.1 G big.1 big.2.2.1 big.2.2.2
    RegularLength (check laws.2.1 H laws.1 one θ) →
      RegularLength (check big.2.1 G big.1 one.val θ.val) := by
  let e := rankInclusion height
  let H := e.restrictGeneric G
  let big := e.map_order_laws laws
  letI := generic_extension_zf laws.2.1 H laws.1 laws.2.2.1 laws.2.2.2
  letI := generic_extension_zf big.2.1 G big.1 big.2.2.1 big.2.2.2
  let c := checkEmbedding big.2.1 G big.1 big.2.2.1 big.2.2.2
  let h := (c.map_ordinal height.val height.ordinal).toOrdinal
  change RegularLength (check laws.2.1 H laws.1 one θ) →
    RegularLength (check big.2.1 G big.1 one.val θ.val)
  intro regular
  obtain ⟨E,edges,checks,_⟩ := rank_quotient_equiv_from_outer height laws G supply
  letI : Nonempty (Points h) := ⟨E (check laws.2.1 H laws.1 one θ)⟩
  letI : (Points h)↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := zf_of_membership_equiv E edges
  have localReg := (regular_length_equiv E edges _).mp regular
  have outerReg := (rank_regular_length_iff h _).mp localReg
  rw [checks] at outerReg
  exact outerReg

end OpenTuring.SetTheory.Forcing.RankForcing
