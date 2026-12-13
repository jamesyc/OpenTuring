module
public import OpenTuring.Theory.I0.Iteration.InverseReflection.ChartMap
public import OpenTuring.Theory.I0.Iteration.InverseReflection.Ladder

public section


open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory.Graphs (function_value_entry)

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Classes (TransitiveClass)
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.Theory.I0.Iteration.InverseReflection
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.FirstOrder.MembershipFragment (Elementary)


open OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.RelativeHierarchy
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {P : V → Prop} [TransitiveClass P] [Nonempty (Subtype P)] [(Subtype P)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
local notation "Point" => Subtype P

/-- The lower restriction of an external stage map is present in that
stage: its graph is itself a subset of the pair-closed lower rank. -/
theorem internal_lower_graph {T g : V} (state : ∀ x, P x ↔ x ∈ T)
    (j : Point → Point) (elem : Elementary (· ∈ ·) j) (fn : g ∈ T ^ T)
    (reads : ∀ x : Point, value g x.val = (j x).val) (w c : Point) (fixed : j w = w)
    (power : c.val = ℘ w.val) (pairClosed : ∀ a ∈ w.val, ∀ b ∈ w.val, (⟨a,b⟩ₖ : V) ∈ w.val) :
    ∃ h : Point, h.val = (g ↾ w.val) ∧ h ∈ w ^ w ∧ h ∈ c ∧ ∀ x ∈ w, value h x = j x := by
  let lower := g ↾ w.val
  have into (x : V) (hx : x ∈ w.val) : value g x ∈ w.val := by
    let a : Point := ⟨x,TransitiveClass.mem w.property hx⟩
    have m := (elem.mem_iff a w).mp hx
    rw [fixed] at m
    exact (reads a).symm ▸ (show (j a).val ∈ w.val from m)
  have small : lower ∈ w.val ^ w.val := by
    apply mem_function.intro
    · intro p hp
      obtain ⟨edge,x,hx,y,rfl⟩ := mem_restrict_iff.mp hp
      letI := IsFunction.of_mem fn
      exact mem_prod_iff.mpr ⟨x,hx,y,value_of_entry edge ▸ into x hx,rfl⟩
    · intro x hx
      have source := (state x).mp (TransitiveClass.mem w.property hx)
      obtain ⟨y,edge,unique⟩ := exists_unique_of_mem_function fn x source
      exact ⟨y,kpair_mem_restrict_iff.mpr ⟨edge,hx⟩,fun z e => unique z (kpair_mem_restrict_iff.mp e).1⟩
  have hC : lower ∈ c.val := by
    rw [power,mem_power_iff]
    intro p hp
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_prod_iff.mp (subset_prod_of_mem_function small p hp)
    exact pairClosed x hx y hy
  let h : Point := ⟨lower,TransitiveClass.mem c.property hC⟩
  have localFn := (class_function_iff h w w).mpr small
  refine ⟨h,rfl,localFn,hC,fun x hx => Subtype.ext ?_⟩
  letI := IsFunction.of_mem fn
  have raw := (class_entry_iff h x (value h x)).mp (function_value_entry localFn hx)
  have edge := (kpair_mem_restrict_iff.mp raw).1
  exact (value_of_entry edge).symm.trans (reads x)

end OpenTuring.Theory.I0.Iteration.InverseReflection
