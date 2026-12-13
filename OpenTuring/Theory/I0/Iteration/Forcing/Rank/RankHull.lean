module
public import OpenTuring.Theory.I0.Iteration.Choice.ChoiceForcingHullChoice
public import OpenTuring.Theory.I0.Iteration.Forcing.Rank.RankLift
public import OpenTuring.Theory.I0.Iteration.Forcing.Rank.RankNames

@[expose] public section


open OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory.Choice (compose_onto)
open OpenTuring.SetTheory.Graphs (function_value_entry)

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.SetTheory.Forcing.RankForcing.StageEmbedding
open OpenTuring.Theory.I0.Iteration
open OpenTuring.SetTheory (MembershipEndEmbedding)
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.FirstOrder.MembershipFragment (Formula)
open OpenTuring.SetTheory.Coding.SetElementarity (domainMem)
open OpenTuring.SetTheory.Graphs
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {C D : Stage V} (J : StageEmbedding C D) {one : V}
variable (topIn : one ∈ D.conditions.val) (top : ∀ p ∈ D.conditions.val, Refines D.order.val p one)

/-- The target set containing the evaluations of the image names of
the ground graph g. -/
noncomputable def imageSet (D : Stage V) (g : V) : D.Extension :=
  (genericNameModel D.trans D.generic D.refl).val (range g ×ˢ D.conditions.val)

theorem levy_small_pool_chart {γ : Ordinal V} {X : V}
    (poset : D.conditions.val = levy γ.val X)
    (order : ∀ p ∈ D.conditions.val, ∀ q ∈ D.conditions.val, Refines D.order.val p q ↔ q ⊆ p)
    (closed : OpenTuring.SetTheory.Rank.SuccClosed γ) (positive : (0 : V) ∈ γ.val)
    (cardinal : ∀ a ∈ γ.val, ¬∃ h ∈ γ.val ^ a, range h = γ.val)
    (small : C.names.val ∈ X) (populated : IsNonempty C.names.val) :
    letI := generic_extension_zf D.trans D.generic D.refl topIn top
    ∃ α : Ordinal D.Extension, ∃ e ∈ (check D.trans D.generic D.refl one C.names.val) ^ α.val,
      range e = check D.trans D.generic D.refl one C.names.val := by
  let := generic_extension_zf D.trans D.generic D.refl topIn top
  let f := checkEmbedding D.trans D.generic D.refl topIn top
  let α := (f.map_ordinal γ.val γ.ordinal).toOrdinal
  exact ⟨α,generic_levy_column D.trans D.generic D.refl topIn top poset order closed positive cardinal small populated⟩

/-- If the reflected pool map is coded by a ground function on the
small pool, the lifted image is a set of the target extension. A
surjection onto the checked small pool supplies an ordinal chart of it. -/
theorem lift_with_chart {g : V} (fn : g ∈ D.names.val ^ C.names.val)
    (acts : ∀ x : C.Name, value g x.val = (J.mapName x).val)
    (chart : letI := generic_extension_zf D.trans D.generic D.refl topIn top
      ∃ α : Ordinal D.Extension, ∃ e ∈ (check D.trans D.generic D.refl one C.names.val) ^ α.val,
        range e = check D.trans D.generic D.refl one C.names.val) :
    letI := generic_extension_zf D.trans D.generic D.refl topIn top
    let H := imageSet D g
    ∃ (L : C.Value → D.Value),
      (∀ a : C.Name, L (C.eval a) = D.eval (J.mapName a)) ∧
      (∀ {n : Nat} (φ : Formula n) (v : Fin n → C.Value),
        φ.eval (domainMem C.images) v ↔ φ.eval (domainMem D.images) (L ∘ v)) ∧
      (∀ z : D.Extension, z ∈ H ↔ ∃ a, (L a).val = z) ∧
      ∃ β : Ordinal D.Extension, ∃ f ∈ H ^ β.val, range f = H := by
  let := generic_extension_zf D.trans D.generic D.refl topIn top
  let N := genericNameModel D.trans D.generic D.refl
  let e := checkEmbedding D.trans D.generic D.refl topIn top
  let B := range g
  let H := N.val (B ×ˢ D.conditions.val)
  obtain ⟨L,atName,elem⟩ := J.lift
  have origin (b : V) : b ∈ B ↔ ∃ a : C.Name, (J.mapName a).val = b := by
    constructor
    · intro member
      obtain ⟨a,edge⟩ := mem_range_iff.mp member
      let x : C.Name := ⟨a,(mem_of_mem_functions fn edge).1⟩
      let := IsFunction.of_mem fn
      exact ⟨x,(acts x).symm.trans (value_of_entry edge)⟩
    · rintro ⟨a,rfl⟩
      exact (acts a) ▸ mem_range_of_kpair_mem (function_value_entry fn a.property)
  have represented (z : D.Extension) : z ∈ H ↔ ∃ a, (L a).val = z := by
    rw [show H = N.val (B ×ˢ D.conditions.val) from rfl,N.full_name]
    constructor
    · rintro ⟨b,hb,rfl⟩
      obtain ⟨a,rfl⟩ := (origin b).mp hb
      exact ⟨C.eval a,congrArg Subtype.val (atName a)⟩
    · rintro ⟨a,rfl⟩
      obtain ⟨u,rfl⟩ := poolValue_surjective C.trans C.generic C.refl a
      exact ⟨(J.mapName u).val,(origin _).mpr ⟨u,rfl⟩,(congrArg Subtype.val (atName u)).symm⟩
  obtain ⟨α,h,surjH,oh⟩ := chart
  have maps := e.map_function (mem_function_range_of_mem_function fn)
  have og : range (e.toEmbedding g) = e.toEmbedding B := by
    apply subset_antisymm (range_subset_of_mem_function maps)
    intro z hz
    obtain ⟨v,hv,rfl⟩ := (e.mem_image_iff z B).mp hz
    obtain ⟨u,edge⟩ := mem_range_iff.mp hv
    exact mem_range_of_kpair_mem ((e.edge_iff g _ _).mpr edge)
  obtain ⟨w,evalFn,ow⟩ := evaluation_graph D.trans D.generic D.refl topIn top B
  exact ⟨L,atName,elem,represented,α,compose (compose h (e.toEmbedding g)) w,
    compose_function (compose_function surjH maps) evalFn,compose_onto evalFn (compose_onto maps oh og) ow⟩

end OpenTuring.SetTheory.Forcing.RankForcing.StageEmbedding
