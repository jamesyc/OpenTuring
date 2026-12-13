module
public import OpenTuring.Theory.I0.Iteration.Choice.ChoiceForcingHullLabels
public import OpenTuring.Theory.I0.Iteration.Forcing.Rank.RankHistoryImage

public section


open OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.SetTheory.Forcing.RankForcing.StageEmbedding

open OpenTuring.Theory.I0.Iteration
open OpenTuring.SetTheory (MembershipEndEmbedding)
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Coding.SetElementarity (domainMem)
open OpenTuring.SetTheory.Rank (cumulativeLevel)
open OpenTuring.SetTheory.OrdinalChoice OpenTuring.SetTheory.Graphs

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {C D : Stage V} (J : StageEmbedding C D)
variable (ct : (∅ : V) ∈ C.conditions.val) (cTop : ∀ p ∈ C.conditions.val, Refines C.order.val p ∅)
variable (dt : (∅ : V) ∈ D.conditions.val) (dTop : ∀ p ∈ D.conditions.val, Refines D.order.val p ∅)

include ct cTop dt dTop in
/-- Woodin's reflected-rule step for Col(γ,<X). A captured name for
the rule and a captured name for its state space give a γ-branch in
the target extension. Short histories in the image are reconstructed
from old sequences of labels in the smaller name's domain. -/
theorem levy_branch_for_captured_rule {γ θ : Ordinal V} {X : V}
    (poset : D.conditions.val = levy γ.val X) (order : D.order.val = extensionOrder D.conditions.val)
    (limit : OpenTuring.SetTheory.Rank.SuccClosed γ) (regular : RegularLength γ.val) (positive : (0 : V) ∈ γ.val)
    (cardinal : ∀ α ∈ γ.val, ¬∃ e ∈ γ.val ^ α, range e = γ.val)
    (shortDC : ∀ α : Ordinal V, α < γ → HistoryChoice α.val)
    (smallPool : C.names.val ∈ X) (shape : C.names.val = cumulativeLevel θ.val)
    (room : γ < θ) (reserve : OpenTuring.SetTheory.Rank.SuccClosed θ) (forcingSmall : C.conditions.val ∈ C.names.val)
    (fixed : ∀ p : C.Point, p.val ∈ cumulativeLevel γ.val → (J.map p).val = p.val)
    {g : V} (gf : g ∈ D.names.val ^ C.names.val) (acts : ∀ b : C.Name, value g b.val = (J.mapName b).val)
    (a r : C.Name) :
    letI := generic_extension_zf D.trans D.generic D.refl dt dTop
    let Y := (D.eval (J.mapName a)).val
    let rule := (D.eval (J.mapName r)).val
    let κ := check D.trans D.generic D.refl ∅ γ.val
    IsNonempty Y →
      (∀ i ∈ κ, ∀ f ∈ Y ^ i, ∃ y ∈ Y, OpenTuring.SetTheory.Coding.AssignmentCode.At (· ∈ ·) rule f y) →
        ∃ s ∈ Y ^ κ, ∀ i ∈ κ, ∀ y, OpenTuring.SetTheory.Coding.AssignmentCode.At (· ∈ ·) s i y →
          OpenTuring.SetTheory.Coding.AssignmentCode.At (· ∈ ·) rule (s ↾ i) y := by
  letI := generic_extension_zf C.trans C.generic C.refl ct cTop
  letI := generic_extension_zf D.trans D.generic D.refl dt dTop
  let j := checkEmbedding D.trans D.generic D.refl dt dTop
  let Y := (D.eval (J.mapName a)).val
  let rule := (D.eval (J.mapName r)).val
  let κ := (j.map_ordinal γ.val γ.ordinal).toOrdinal
  let H := imageSet D g
  have orderReads (p : V) (hp : p ∈ D.conditions.val) (q : V) (hq : q ∈ D.conditions.val) :
      Refines D.order.val p q ↔ q ⊆ p := by
    rw [order,extensionOrder_iff]
    exact ⟨fun h => h.2.2,fun sub => ⟨hp,hq,sub⟩⟩
  have smallChart := levy_small_pool_chart (C := C) (D := D) dt dTop poset orderReads limit positive cardinal smallPool
    ⟨a.val,a.property⟩
  obtain ⟨L,atName,elem,image,α,table,tf,onto⟩ := J.lift_with_chart dt dTop gf acts smallChart
  have yIn : Y ∈ H := (image Y).mpr ⟨C.eval a,congrArg Subtype.val (atName a)⟩
  have rIn : rule ∈ H := (image rule).mpr ⟨C.eval r,congrArg Subtype.val (atName r)⟩
  dsimp only
  intro pop serial
  have domPop : IsNonempty (domain a.val) := by
    obtain ⟨y,hy⟩ := pop.nonempty
    have trans := pool_transitive D.namesTransitive D.trans D.generic D.refl
    let v : D.Value := ⟨y,trans.transitive Y (D.eval (J.mapName a)).property y hy⟩
    have seen : (OpenTuring.FirstOrder.MembershipFragment.Formula.ex (.mem 0 1)).eval (domainMem D.images) (L ∘ ![C.eval a]) := by
      refine ⟨v,?_⟩
      change y ∈ (L (C.eval a)).val
      rw [atName]
      exact hy
    obtain ⟨u,hu⟩ := (elem (.ex (.mem 0 1)) ![C.eval a]).mpr seen
    obtain ⟨b,p,hit,_,_⟩ := ((genericNameModel C.trans C.generic C.refl).members u.val a.val).mp hu
    exact ⟨b,mem_domain_of_kpair_mem hit⟩
  apply choice_from_lifted_hull (domainMem C.images)
    (pool_transitive D.namesTransitive D.trans D.generic D.refl) L elem image κ α tf onto yIn rIn pop _ serial
  intro i hi f fn
  obtain ⟨t,ht,rfl⟩ := (j.mem_image_iff i γ.val).mp hi
  let τ := (γ.ordinal.of_mem ht).toOrdinal
  have cl : ClosedChoice.ClosedThrough D.conditions.val D.order.val τ := by
    rw [order,poset]
    exact levy_closed_through γ τ regular positive ht shortDC X
  obtain ⟨s,labels,entries⟩ := J.ground_labels_for_history dt dTop L atName elem image gf acts a domPop τ (shortDC τ ht) cl f fn
  have indices := J.fixed_index_names θ γ shape (le_of_lt room) limit fixed ht
  obtain ⟨name,same⟩ := J.reconstruct_history ct cTop dt dTop L atName elem θ γ reserve room shape forcingSmall
    a τ (le_of_lt ht) labels indices fn entries
  exact (image f).mpr ⟨C.eval name,same⟩

end OpenTuring.SetTheory.Forcing.RankForcing.StageEmbedding
