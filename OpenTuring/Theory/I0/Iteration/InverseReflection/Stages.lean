module
public import OpenTuring.Theory.I0.Iteration.InverseReflection.Sequence
public import OpenTuring.Theory.I0.Iteration.Hulls.StableHullIteration
public import OpenTuring.Theory.I0.Iteration.Limit.TailCollapseRankMap
public import OpenTuring.Theory.I0.Iteration.Theta

public section

open OpenTuring.SetTheory.Classes (RelativeConstructible class_mem)

open OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory.Graphs (function_value_entry)

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Graphs

open OpenTuring.SetTheory.Classes (ConstructiblePoint basePoint)

namespace OpenTuring.Theory.I0.Iteration
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.RelativeHierarchy OpenTuring.SetTheory.Graphs InverseReflection

open OpenTuring.SetTheory.Rank (cumulativeLevel_mono)
open OpenTuring.SetTheory.Coding.SetAssignments (at_iff_mem_kpair CodedElementary)
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private theorem restriction_to_lower {X U D T W W' h seed : V} (outer : Restricts X U D T h)
    (inner : Restricts X U W W' seed) (included : W ⊆ D) : h ↾ W = seed := by
  apply mem_ext_iff.mpr
  intro p
  constructor
  · rintro edge
    obtain ⟨e,a,ha,b,rfl⟩ := mem_restrict_iff.mp edge
    exact (inner.map_iff ha).mp ((outer.map_iff (included _ ha)).mpr e)
  · intro edge
    obtain ⟨a,ha,b,_,rfl⟩ := mem_prod_iff.mp (subset_prod_of_mem_function inner.1 _ edge)
    exact kpair_mem_restrict_iff.mpr ⟨(outer.map_iff (included _ ha)).mp ((inner.map_iff ha).mpr edge),ha⟩

/-- A constructible restriction on a fixed stage is an elementary graph
inside L(X) and restricts there to the original proper lower seed. -/
theorem Witness.internal_stage_restriction {height κ W X U seed : V} (w : Witness height κ W X U seed)
    [ (ConstructiblePoint X)↓[ℒₛₑₜ] ⊧* 𝗭𝗙] (d : ConstructiblePoint X)
    (fixed : w.classMap d = d) (contains : X ⊆ d.val)
    (available : ∃ T g, RelativeConstructible X g ∧ Restricts X U d.val T g) :
    ∃ h ∈ d ^ d, CodedElementary d h ∧ (∀ x ∈ d, value h x = w.classMap x) ∧
      (h ↾ (⋃ˢ (basePoint X))).val = seed := by
  let Point := ConstructiblePoint X
  obtain ⟨T,g,known,restriction⟩ := available
  let h : Point := ⟨g,known⟩
  have edge (x : Point) (hx : x ∈ d) (y : V) :
      OpenTuring.SetTheory.Coding.AssignmentCode.At (fun a b : V => a ∈ b) g x.val y ↔ y = (w.classMap x).val :=
    (restriction.2 x.val hx y).trans ⟨fun atY => (w.classMap_value x y atY).symm,by rintro rfl; exact w.classMap_at x⟩
  have raw : g ∈ d.val ^ d.val := by
    apply mem_function_of_mem_function_of_subset (mem_function_range_of_mem_function restriction.1)
    rintro y hy
    obtain ⟨x,hit⟩ := mem_range_iff.mp hy
    have hx := (mem_of_mem_functions restriction.1 hit).1
    let a : Point := ⟨x,class_mem d.property hx⟩
    have out := (edge a hx y).mp ((at_iff_mem_kpair g _ _).mpr hit)
    rw [out,← fixed]
    exact (OpenTuring.FirstOrder.MembershipFragment.Elementary.mem_iff w.classMap_elementary a d).mp hx
  have fn := (class_function_iff h d d).mpr raw
  have coded := coded_elementary_of_class_restriction w.classMap_elementary w.classMap_fixes_naturals fixed raw edge
  have lower : W ⊆ X := by
    rw [w.lowerLevel,w.carrier]
    exact cumulativeLevel_mono (le_of_lt w.heightOrdinal.toOrdinal.lt_succ)
  refine ⟨h,fn,class_codedElementary_of_ambient coded,fun x hx => ?_,?_⟩
  · apply Subtype.ext
    have e := (class_entry_iff h x (value h x)).mp (function_value_entry fn hx)
    exact (edge x hx _).mp ((at_iff_mem_kpair g _ _).mpr e)
  · rw [class_restrict_val fn,w.lowerPoint_val]
    exact restriction_to_lower restriction w.codedRestriction (subset_trans lower contains)

end OpenTuring.Theory.I0.Iteration
