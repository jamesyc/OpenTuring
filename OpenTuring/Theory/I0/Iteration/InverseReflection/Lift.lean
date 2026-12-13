module
public import OpenTuring.SetTheory.Coding.DecodedElementarity
public import OpenTuring.Theory.I0.Iteration.Ultrapower.ClassRestrictions
public import OpenTuring.Theory.I0.Iteration.InverseReflection.Core

public section


open OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory.Graphs (function_value_entry)

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.Theory.I0.Iteration.InverseReflection
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.Theory.I0.Iteration OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.RelativeHierarchy
open OpenTuring.SetTheory.Coding.SetElementarity (elementary_preserves_subset)
open OpenTuring.SetTheory.Coding.SetAssignments (CodedElementary at_iff_mem_kpair at_defines)
open OpenTuring.SetTheory.Coding.AssignmentCode (Domain)
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Truth of a definable binary test passes to the inverse graph if each
factor preserves it. The catch-up time is taken inside the model. -/
theorem inverse_test {D S maps J : V} (sub : D ⊆ S) (sys : CarrierSystem S maps) (fn : J ∈ S ^ D)
    (reads : ∀ x ∈ D, ∀ y, (⟨x,y⟩ₖ : V) ∈ J ↔ InverseValue S maps x y)
    {R : V → V → Prop} (defined : ℒₛₑₜ-relation[V] R)
    (step : ∀ n ∈ (ω : V), ∀ x ∈ S, ∀ y ∈ S, R x y ↔ R (value (znth maps n) x) (value (znth maps n) y))
    {x y : V} (hx : x ∈ D) (hy : y ∈ D) : R x y ↔ R (value J x) (value J y) := by
  obtain ⟨i,hi,l⟩ := (reads x hx _).mp (function_value_entry fn hx)
  obtain ⟨j,hj,r⟩ := (reads y hy _).mp (function_value_entry fn hy)
  obtain ⟨m,hm,im,jm⟩ := common_time hi hj
  rw [← l m hm im,← r m hm jm]
  exact prefix_compares sys defined step m hm x (sub _ hx) y (sub _ hy)

theorem factor_subset {D k : V} (transitive : IsTransitive D) (fn : k ∈ D ^ D) (coded : CodedElementary D k)
    {x y : V} (hx : x ∈ D) (hy : y ∈ D) : x ⊆ y ↔ value k x ⊆ value k y := by
  let E := fun a b : V => a ∈ b
  let a : Domain E D := ⟨x,hx⟩
  let b : Domain E D := ⟨y,hy⟩
  obtain ⟨f,graph,elementary⟩ := coded.decoded_elementary
  have l := (graph.at_iff a _).mp ((at_iff_mem_kpair _ _ _).mpr (function_value_entry fn hx))
  have r := (graph.at_iff b _).mp ((at_iff_mem_kpair _ _ _).mpr (function_value_entry fn hy))
  exact l ▸ r ▸ elementary_preserves_subset transitive elementary a b

theorem lift_reads (W J A b : V) : b ∈ carrierLift W J A ↔ b ∈ W ∧
    ∃ d ∈ W, ∃ z, (⟨A ∩ d,z⟩ₖ : V) ∈ J ∧ b ∈ z := by
  have law := (carrierLift_defines (V := V)).iff ![carrierLift W J A,W,J,A]
  have holds := law.mpr rfl
  have reads : ∀ b, b ∈ carrierLift W J A ↔ b ∈ W ∧ ∃ d ∈ W, ∃ z, (⟨A ∩ d,z⟩ₖ : V) ∈ J ∧ b ∈ z := by
    simpa [carrierLiftDef,inter.defined.iff,OpenTuring.SetTheory.Coding.SetAssignments.at_defines.iff,at_iff_mem_kpair,Matrix.comp_vecCons',Function.comp_def,
      Matrix.vec_single_eq_const] using holds
  exact reads b

/-- The canonical union of bounded images extends an inverse embedding
on its old domain and reads membership in every lifted subset exactly on
points of the image. It is defined even for subsets outside the old rank. -/
theorem inverse_lift_graph {D W J : V} (sub : D ⊆ W) (tr : IsTransitive W) (fn : J ∈ W ^ D)
    (singletons : ∀ x ∈ D, ({x} : V) ∈ D)
    (inclusion : ∀ x ∈ D, ∀ y ∈ D, x ⊆ y → value J x ⊆ value J y)
    (reflects : ∀ x ∈ D, ∀ y ∈ D, x ∈ y ↔ value J x ∈ value J y) :
    ∃ K ∈ (℘ W) ^ (℘ D),
      (∀ A ∈ ℘ D, value K A = carrierLift W J A) ∧
      (∀ a ∈ D, a ⊆ D → value K a = value J a) ∧
      (∀ x ∈ D, ∀ A ∈ ℘ D, value J x ∈ value K A ↔ x ∈ A) ∧ Injective K := by
  let K := parameterGraph (carrierLift W) (carrierLift_definable W) (℘ D) J
  have row {A z : V} (hA : A ∈ ℘ D) : (⟨A,z⟩ₖ : V) ∈ K ↔ z = carrierLift W J A :=
    (parameterGraph_apply _ _ _ _ _ _).trans (and_iff_right hA)
  have entryIn {A : V} : carrierLift W J A ∈ ℘ W :=
    mem_power_iff.mpr fun b hb => ((lift_reads W J A b).mp hb).1
  have fnK : K ∈ (℘ W) ^ (℘ D) := parameterGraph_function _ (carrierLift_definable W) _ _ J (fun _ _ => entryIn)
  letI := IsFunction.of_mem fnK
  letI := IsFunction.of_mem fn
  have hits {A : V} (hA : A ∈ ℘ D) : value K A = carrierLift W J A := value_of_entry ((row hA).mpr rfl)
  have oldIn {x : V} (hx : x ∈ D) := (mem_of_mem_functions fn (function_value_entry fn hx)).2
  have member {x A : V} (hx : x ∈ D) (hA : A ∈ ℘ D) : value J x ∈ value K A ↔ x ∈ A := by
    rw [hits hA,lift_reads]
    constructor
    · rintro ⟨_,d,_,z,edge,inside⟩
      have input := (mem_of_mem_functions fn edge).1
      have zEq := value_of_entry edge
      exact (mem_inter_iff.mp ((reflects _ hx _ input).mpr (zEq.symm ▸ inside))).1
    · intro inA
      have single := singletons x hx
      have same : A ∩ ({x} : V) = {x} := inter_eq_right_of_subset (fun z hz => (mem_singleton_iff.mp hz).symm ▸ inA)
      exact ⟨oldIn hx,{x},sub _ single,_,same.symm ▸ function_value_entry fn single,(reflects _ hx _ single).mp (mem_singleton_iff.mpr rfl)⟩
  refine ⟨K,fnK,fun _ => hits,fun a ha small => ?_,fun _ hx _ hA => member hx hA,?_⟩
  · rw [hits (mem_power_iff.mpr small)]
    apply mem_ext_iff.mpr
    intro y
    rw [lift_reads]
    constructor
    · rintro ⟨_,d,_,v,edge,yv⟩
      have input := (mem_of_mem_functions fn edge).1
      exact inclusion _ input a ha (fun z hz => (mem_inter_iff.mp hz).1) y ((value_of_entry edge).symm ▸ yv)
    · intro inside
      refine ⟨tr.transitive _ (oldIn ha) _ inside,a,sub _ ha,_,?_,inside⟩
      have eq : a ∩ a = a := inter_eq_right_of_subset (subset_refl _)
      rw [eq]
      exact function_value_entry fn ha
  · intro A B z l r
    have hA := (mem_of_mem_functions fnK l).1
    have hB := (mem_of_mem_functions fnK r).1
    have eq := (value_of_entry l).trans (value_of_entry r).symm
    apply mem_ext_iff.mpr
    intro x
    constructor
    · intro hx
      have hd := (mem_power_iff.mp hA) x hx
      exact (member hd hB).mp (eq ▸ (member hd hA).mpr hx)
    · intro hx
      have hd := (mem_power_iff.mp hB) x hx
      exact (member hd hA).mp (eq.symm ▸ (member hd hB).mpr hx)

/-- Membership between lifted carrier values reflects membership of
the source subsets. A bounded image forces the source to be bounded. -/
theorem carrierLift_mem_iff {D W J A B : V} (trD : IsTransitive D) (trW : IsTransitive W)
    (sub : D ⊆ W) (fn : J ∈ W ^ D)
    (singletons : ∀ x ∈ D, ({x} : V) ∈ D) (subsets : ∀ d ∈ D, ∀ x ⊆ d, x ∈ D)
    (mono : ∀ x ∈ D, ∀ y ∈ D, x ⊆ y → value J x ⊆ value J y)
    (mem : ∀ x ∈ D, ∀ y ∈ D, x ∈ y ↔ value J x ∈ value J y)
    (cover : ∀ b ∈ W, ∃ d ∈ D, b ⊆ value J d) (a : A ∈ ℘ D) (b : B ∈ ℘ D) :
    A ∈ B ↔ carrierLift W J A ∈ carrierLift W J B := by
  obtain ⟨K,_,read,agrees,reflects,_⟩ := inverse_lift_graph sub trW fn singletons mono mem
  have readMem {x : V} (hx : x ∈ D) {Y : V} (hY : Y ∈ ℘ D) :
      value J x ∈ carrierLift W J Y ↔ x ∈ Y := by
    rw [← read _ hY]
    exact reflects x hx Y hY
  have old {x : V} (hx : x ∈ D) : carrierLift W J x = value J x :=
    (read _ (mem_power_iff.mpr (trD.transitive x hx))).symm.trans (agrees x hx (trD.transitive x hx))
  constructor
  · intro h
    have hD := (mem_power_iff.mp b) A h
    rw [old hD]
    exact (readMem hD b).mpr h
  · intro h
    have aw := ((lift_reads W J B _).mp h).1
    obtain ⟨d,hd,le⟩ := cover _ aw
    have under : A ⊆ d := by
      intro x hx
      have hD := (mem_power_iff.mp a) x hx
      exact (mem x hD d hd).mpr (le _ ((readMem hD a).mpr hx))
    have hD := subsets d hd _ under
    rw [old hD] at h
    exact (readMem hD b).mp h

end OpenTuring.Theory.I0.Iteration.InverseReflection
