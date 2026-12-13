module
public import OpenTuring.Theory.I0.LowerCofinality
public import OpenTuring.Theory.I0.Representatives
public import OpenTuring.SetTheory.Rank.FoundationRankMap

/-! An internal graph for the restriction to the fixed carrier. -/
@[expose] public section

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory.Rank (cumulativeLevel mem_cumulativeLevel)

open OpenTuring.SetTheory.Graphs (atDef)

open OpenTuring.SetTheory.Classes (ConstructiblePoint basePoint TransitiveClass)

namespace OpenTuring.Theory.I0

open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Classes OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.Rank

attribute [local irreducible] MapAt

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

def liftReadsDef (d g a : V) : Semiformula ℒₛₑₜ V 1 :=
  “b. ∃ t ∈ &d, ∃ z input, !(Rewriting.emb inter.dfn) input &a t ∧ !(Rewriting.emb atDef) &g input z ∧ b ∈ z”

theorem liftReads_eval (d g a : V) :
    ∀ v : Fin 1 → V, (liftReadsDef d g a).Eval v id ↔
      ∃ t ∈ d, ∃ z, (⟨a ∩ t,z⟩ₖ : V) ∈ g ∧ v 0 ∈ z := by
  intro v
  simp [liftReadsDef, inter.defined.iff, at_defines.iff, Matrix.comp_vecCons', Matrix.vec_single_eq_const,
    Function.comp_def]

noncomputable def carrierLift (d g a : V) : V :=
  sep d (fun b => ∃ t ∈ d, ∃ z, (⟨a ∩ t,z⟩ₖ : V) ∈ g ∧ b ∈ z) ⟨_, liftReads_eval d g a⟩

theorem mem_carrierLift (d g a b : V) :
    b ∈ carrierLift d g a ↔ b ∈ d ∧ ∃ t ∈ d, ∃ z, (⟨a ∩ t,z⟩ₖ : V) ∈ g ∧ b ∈ z :=
  mem_sep_iff

def carrierLiftDef : SetTheorySemisentence 4 :=
  “y d g a. ∀ b, b ∈ y ↔ b ∈ d ∧ ∃ t ∈ d, ∃ z input,
    !inter.dfn input a t ∧ !atDef g input z ∧ b ∈ z”

theorem carrierLift_defines :
    DefinedFunction (fun v : Fin 3 → V => carrierLift (v 0) (v 1) (v 2)) carrierLiftDef := by
  refine .mk fun v => ?_
  change carrierLiftDef.Evalb v ↔ v 0 = carrierLift (v 1) (v 2) (v 3)
  rw [mem_ext_iff]
  simp [carrierLiftDef, mem_carrierLift, inter.defined.iff, at_defines.iff,
    Matrix.comp_vecCons', Function.comp_def, Matrix.vec_single_eq_const]

variable {height κ lower X U graph : V} [(ConstructiblePoint X)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
local notation "W" => ConstructiblePoint X

set_option maxHeartbeats 700000 in
theorem Witness.carrier_lift_eq (w : Witness height κ lower X U graph)
    (closed : ∀ α < w.heightOrdinal.toOrdinal, α.succ < w.heightOrdinal.toOrdinal)
    (a : W) (ha : a.val ∈ X) :
    w.classMap a = carrierLift (⋃ˢ basePoint X) (⟨graph, w.proper⟩ : W) a := by
  let C := basePoint X
  let D : W := ⋃ˢ C
  let S : W := ⟨graph, w.proper⟩
  have powerEq : X = ℘ lower :=
    w.carrier.trans ((OpenTuring.SetTheory.Rank.level_succ w.heightOrdinal.toOrdinal).trans (congrArg power w.lowerLevel.symm))
  have lowerEq : D.val = lower := (class_sUnion_val C).trans
    ((congrArg sUnion powerEq).trans (union_powerset lower))
  have fixC : w.classMap C = C := Subtype.ext (w.classMap_value C w.fixesCarrier)
  have imageMem : (w.classMap a).val ∈ X := by
    have law := w.classMap_elementary “x y. x ∈ y” ![a,C]
    change a.val ∈ X ↔ (w.classMap a).val ∈ (w.classMap C).val at law
    rw [fixC] at law
    exact law.mp ha
  have subset : (w.classMap a).val ⊆ lower := mem_power_iff.mp (powerEq ▸ imageMem)
  have intersectionIn (t : W) (ht : t ∈ D) : (a ∩ t).val ∈ lower := by
    let H := w.heightOrdinal.toOrdinal
    have ht' : t.val ∈ cumulativeLevel H.val := w.lowerLevel ▸ (lowerEq ▸ ht)
    obtain ⟨β, hβ, fit⟩ := (mem_cumulativeLevel H).mp ht'
    rw [TransitiveClass.inter_val, w.lowerLevel]
    exact (mem_cumulativeLevel H).mpr ⟨β,hβ,fun u hu => fit u (mem_inter_iff.mp hu).2⟩
  have intersectionMap (t : W) : w.classMap (a ∩ t) = w.classMap a ∩ w.classMap t := by
    simpa [Matrix.comp_vecCons', Function.comp_def, Matrix.vec_single_eq_const] using
      (w.classMap_definable_function inter.defined ![a,t])
  have graphEdge (t : W) (ht : t ∈ D) :
      (⟨a ∩ t,w.classMap (a ∩ t)⟩ₖ : W) ∈ S :=
    (class_entry_iff S (a ∩ t) (w.classMap (a ∩ t))).mpr
      ((w.restriction.map_iff (intersectionIn t ht)).mp (w.classMap_at (a ∩ t)))
  apply mem_ext_iff.mpr
  intro b
  change b ∈ w.classMap a ↔ b ∈ carrierLift D S a
  rw [mem_carrierLift]
  constructor
  · intro hb
    have inLower := subset b.val hb
    have inD : b ∈ D := Eq.mpr (congrArg (fun d : V => b.val ∈ d) lowerEq) inLower
    obtain ⟨t, ht, z, mapped, hz⟩ := w.lower_map_cofinal closed inLower
    let t' : W := ⟨t, class_mem D.property (lowerEq.symm ▸ ht)⟩
    have inD' : t' ∈ D := Eq.mpr (congrArg (fun d : V => t ∈ d) lowerEq) ht
    have hit : b ∈ w.classMap t' := Eq.mpr (congrArg (fun d : V => b.val ∈ d) (w.classMap_value t' mapped)) hz
    exact ⟨inD, t', inD', w.classMap (a ∩ t'), graphEdge t' inD',
      (intersectionMap t').symm ▸ mem_inter_iff.mpr ⟨hb,hit⟩⟩
  · rintro ⟨_, t, ht, z, edge, hb⟩
    have eq : z = w.classMap (a ∩ t) := Subtype.ext
      ((exists_unique_of_mem_function w.restriction.1 _ (intersectionIn t ht)).unique
        ((class_entry_iff S (a ∩ t) z).mp edge)
        ((class_entry_iff S (a ∩ t) (w.classMap (a ∩ t))).mp (graphEdge t ht)))
    have hit : b ∈ w.classMap a ∩ w.classMap t := (eq.trans (intersectionMap t)) ▸ hb
    exact (mem_inter_iff.mp hit).1

set_option maxHeartbeats 700000 in
theorem Witness.carrier_graph_constructible (w : Witness height κ lower X U graph)
    (closed : ∀ α < w.heightOrdinal.toOrdinal, α.succ < w.heightOrdinal.toOrdinal) :
    ∃ g, RelativeConstructible X g ∧ Restricts X U X X g := by
  let C := basePoint X
  let D : W := ⋃ˢ C
  let S : W := ⟨graph, w.proper⟩
  let E (a : W) := carrierLift D S a
  have defined : ℒₛₑₜ-function₁[W] E := by
    let : ℒₛₑₜ-function₃[W] carrierLift := carrierLift_defines.to_definable
    exact DefinableFunction₃.comp (F := carrierLift) (DefinableFunction.const D)
      (DefinableFunction.const S) (DefinableFunction.projection 0)
  let f := Representative.ofDefinable E defined
  have fixC : w.classMap C = C := Subtype.ext (w.classMap_value C w.fixesCarrier)
  have computed (a : W) (ha : a ∈ C) : E a ∈ C := by
    have law := w.classMap_elementary “x y. x ∈ y” ![a,C]
    change a ∈ C ↔ w.classMap a ∈ w.classMap C at law
    rw [fixC, w.carrier_lift_eq closed a ha] at law
    exact law.mp ha
  have fn : f.graph ∈ (C ^ C : W) := by
    apply mem_function_of_mem_function_of_subset f.class_function
    intro y hy
    obtain ⟨a, edge⟩ := mem_range_iff.mp hy
    have ha := (mem_of_mem_functions f.class_function edge).1
    have eq := f.value_of_entry a y ha edge
    rw [← eq, Representative.ofDefinable_value E defined a ha]
    exact computed a ha
  have ambient := (class_function_iff f.graph C C).mp fn
  refine ⟨f.graph.val, f.graph.property, ambient, fun a ha b => ?_⟩
  let x : W := ⟨a, class_mem C.property ha⟩
  have edge : (⟨a,(w.classMap x).val⟩ₖ : V) ∈ f.graph.val :=
    (class_entry_iff f.graph x (w.classMap x)).mp (by
      rw [w.carrier_lift_eq closed x ha]
      exact Representative.ofDefinable_entry E defined x ha)
  constructor
  · intro h
    have same := (exists_unique_of_mem_function ambient a ha).unique h edge
    exact same.symm ▸ w.classMap_at x
  · intro h
    exact (w.classMap_value x h) ▸ edge

end OpenTuring.Theory.I0
