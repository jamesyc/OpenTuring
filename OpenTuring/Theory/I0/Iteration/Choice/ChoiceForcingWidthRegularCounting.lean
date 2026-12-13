module
public import OpenTuring.Theory.I0.Iteration.Choice.ChoiceForcingWidthRegularProduct
public section

open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory.Choice (compose_onto definable_ordinal_selector)
open OpenTuring.SetTheory.Graphs (function_value_entry)

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.SetTheory.Forcing
open OpenTuring.Theory.I0.Iteration
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.Collapse
open OpenTuring.SetTheory.Rank (cumulativeLevel)
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

set_option maxHeartbeats 400000 in
/-- For each ordinal-valued row indexed by Q, its increasing enumeration
has length below the inaccessible rank containing Q. The enumerations
are uniform, so no choice of lists for a family of rows is required. -/
theorem compress_small_factor (A Q : V) (μ θ : Ordinal V) (big : Iteration.Inaccessible μ.val)
    (small : Q ∈ cumulativeLevel μ.val) (zero : (0 : V) ∈ θ.val) {f : V}
    (fn : f ∈ θ.val ^ (A ×ˢ Q)) (onto : range f = θ.val) :
    ∃ g ∈ θ.val ^ (A ×ˢ μ.val), range g = θ.val := by
  letI := IsFunction.of_mem fn
  let row (i y : V) := ∃ p ∈ Q, (⟨(⟨i,p⟩ₖ : V),y⟩ₖ : V) ∈ f
  have dr : ℒₛₑₜ-relation[V] row := by unfold row; definability
  let S (i : V) := sep θ.val (row i) (by definability)
  have Sread (i y : V) : y ∈ S i ↔ y ∈ θ.val ∧ row i y := mem_sep_iff
  have dS : ℒₛₑₜ-function₁[V] S := by
    let spec (b i : V) := ∀ y, y ∈ b ↔ y ∈ θ.val ∧ row i y
    have d : ℒₛₑₜ-relation[V] spec := by unfold spec; definability
    exact d.of_iff fun v => by
      change (v 0 = S (v 1)) ↔ ∀ y, y ∈ v 0 ↔ y ∈ θ.val ∧ row (v 1) y
      simp only [← Sread,mem_ext_iff]
  let E := boundedRelationGraph θ.val θ.val (fun x y : V => x ∈ y) (by definability)
  have rel {i x y : V} (hx : x ∈ S i) (hy : y ∈ S i) : (⟨x,y⟩ₖ : V) ∈ E ↔ x ∈ y := by
    unfold E
    rw [boundedRelationGraph_reads]
    exact ⟨fun h => h.2.2,fun h => ⟨((Sread i x).mp hx).1,((Sread i y).mp hy).1,h⟩⟩
  let code (i : V) := chooseOrder (S i) E
  have dCode : ℒₛₑₜ-function₁[V] code := by have := chooseOrder_definable (V := V); unfold code; definability
  have spec (i : V) : OrdinalOrderCode (S i) E (code i) := by
    apply chooseOrder_spec
    · intro Z sub pop
      letI : IsNonempty Z := pop
      obtain ⟨x,hx,least⟩ := SetTheory.foundation Z
      exact ⟨x,hx,fun y hy edge => least y hy ((rel (sub y hy) (sub x hx)).mp edge)⟩
    · intro x hx y hy
      let a := (θ.ordinal.of_mem ((Sread i x).mp hx).1).toOrdinal
      let b := (θ.ordinal.of_mem ((Sread i y).mp hy).1).toOrdinal
      rcases lt_trichotomy a b with lt | eq | gt
      · exact .inl ((rel hx hy).mpr lt)
      · exact .inr (.inl (congrArg Ordinal.val eq))
      · exact .inr (.inr ((rel hy hx).mpr gt))
  let H (z : V) := kpair.π₂ (code (kpair.π₁ z))
  have dH : ℒₛₑₜ-function₁[V] H :=
    DefinableFunction₁.comp (F := kpair.π₂) (hF := kpair.π₂.definable)
      (DefinableFunction₁.comp (F := code) (hF := dCode) kpair.π₁.definable)
  let test (z y : V) := y ∈ θ.val ∧ (⟨y,kpair.π₂ z⟩ₖ : V) ∈ H z
  have dTest : ℒₛₑₜ-relation[V] test :=
    (DefinableRel.comp (P := Membership.mem) (DefinableFunction.const θ.val) (DefinableFunction.projection 1)).and
      (DefinableRel.comp (P := Membership.mem) (DefinableFunction₁.comp (hF := dH) (DefinableFunction.projection 0))
        (DefinableFunction₂.comp (F := kpair) (DefinableFunction.projection 1)
          (DefinableFunction₁.comp (hF := kpair.π₂.definable) (DefinableFunction.projection 0))))
  obtain ⟨F,dF,sel⟩ := definable_ordinal_selector test dTest
  have picked (z : V) : F z ∈ θ.val := by
    rcases sel z with ok | no
    · exact ok.2.1.1
    · exact no.2 ▸ zero
  let g := functionGraphOver (A ×ˢ μ.val) F dF
  have gg : g ∈ θ.val ^ (A ×ˢ μ.val) := functionGraphOver_function _ _ _ _ fun z _ => picked z
  refine ⟨g,gg,mem_ext_iff.mpr fun y => ⟨range_subset_of_mem_function gg y,fun hy => ?_⟩⟩
  obtain ⟨z,edge⟩ := mem_range_iff.mp (onto.symm ▸ hy)
  obtain ⟨i,hi,p,hp,rfl⟩ := mem_prod_iff.mp (mem_of_mem_functions fn edge).1
  obtain ⟨O,h,shape,ord,c⟩ := spec i
  have yS := (Sread i y).mpr ⟨hy,p,hp,edge⟩
  obtain ⟨b,hb,yb⟩ := exists_of_mem_function c.function y yS
  have short : ord.toOrdinal ≤ μ := by
    apply le_of_not_gt
    intro tooLarge
    let vals (q : V) := value f (⟨i,q⟩ₖ : V)
    have dVals : ℒₛₑₜ-function₁[V] vals := by unfold vals; definability
    have rv := functionGraphOver_function Q (S i) vals dVals (fun q hq =>
      let e := function_value_entry fn (kpair_mem_iff.mpr ⟨hi,hq⟩)
      (Sread i _).mpr ⟨(mem_of_mem_functions fn e).2,q,hq,e⟩)
    have covers : range (functionGraphOver Q vals dVals) = S i := by
      refine mem_ext_iff.mpr (fun x => ⟨range_subset_of_mem_function rv x,fun hx => ?_⟩)
      obtain ⟨q,hq,qx⟩ := ((Sread i x).mp hx).2
      exact mem_range_of_kpair_mem ((functionGraphOver_apply _ _ _ _ _).mpr ⟨hq,(value_of_entry qx).symm⟩)
    have merged := compose_function rv c.function
    have fills := compose_onto c.function covers c.onto
    apply small_graph_misses big small (IsFunction.of_mem merged)
    intro v hv
    obtain ⟨q,qv⟩ := mem_range_iff.mp (fills.symm ▸ ord.toIsTransitive.transitive _ tooLarge _ hv)
    exact ⟨q,(mem_of_mem_functions merged qv).1,qv⟩
  let u := (⟨i,b⟩ₖ : V)
  have read (v : V) : test u v ↔ v ∈ θ.val ∧ (⟨v,b⟩ₖ : V) ∈ h := by
    simp only [test,H,u,kpair.π₁_kpair,kpair.π₂_kpair,shape]
  have found := ((sel u).resolve_right fun no => no.1 ⟨y,θ.ordinal.of_mem hy,(read y).mpr ⟨hy,yb⟩⟩).2.1
  have eq : F u = y := (c.reflects _ _ _ _ ((read _).mp found).2 yb).1.mpr rfl
  exact mem_range_of_kpair_mem ((functionGraphOver_apply _ _ _ u y).mpr ⟨kpair_mem_iff.mpr ⟨hi,short _ hb⟩,eq.symm⟩)

end OpenTuring.SetTheory.Forcing
