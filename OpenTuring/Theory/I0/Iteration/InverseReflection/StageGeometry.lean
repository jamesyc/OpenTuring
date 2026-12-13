module
public import OpenTuring.Theory.I0.Iteration.InverseReflection.LocalRoot
public import OpenTuring.Theory.I0.Iteration.InverseReflection.Sequence

public section


open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory.Graphs (function_value_entry)

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Classes (TransitiveClass)
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.Theory.I0.Iteration.InverseReflection
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Rank (cumulativeLevel)
open OpenTuring.SetTheory.Coding.SetAssignments (CodedElementary mem_universe at_iff_mem_kpair)
open OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.RelativeHierarchy OpenTuring.Theory.I0.Iteration
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {P : V → Prop} [TransitiveClass P] [Nonempty (Subtype P)] [(Subtype P)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
local notation "Pt" => Subtype P

/-- A ZF reserve stage containing the actual rank carrier computes its
power and every smaller rank correctly. -/
theorem reserve_rank_geometry (height : Ordinal V) (w c : Pt)
    (lower : w.val = cumulativeLevel height.val) (power : c.val = ℘ w.val) :
    c = ℘ w ∧ ∀ α : Ordinal V, α ≤ height →
      ∃ a : Pt, a.val = α.val ∧ IsOrdinal a ∧ (cumulativeLevel a).val = cumulativeLevel α.val := by
  have has (a : Ordinal V) (le : a ≤ height) : P a.val := by
    apply TransitiveClass.mem c.property
    rw [power,mem_power_iff,lower]
    exact subset_trans le (OpenTuring.SetTheory.Rank.ordinal_subset_level height)
  constructor
  · apply Subtype.ext
    apply mem_ext_iff.mpr
    intro z
    rw [TransitiveClass.power_mem_iff]
    exact ⟨fun e => ⟨mem_power_iff.mp (power ▸ e),TransitiveClass.mem c.property e⟩,
      fun ⟨sub,_⟩ => power.symm ▸ mem_power_iff.mpr sub⟩
  · intro α le
    let a : Pt := ⟨α,has α le⟩
    have named := (TransitiveClass.ordinal_iff a).mpr α.ordinal
    exact ⟨a,rfl,named,TransitiveClass.cumulativeLevel_val_through height (lower ▸ w.property) has α le⟩

private theorem assignment_of_function {D g : V} (fn : g ∈ D ^ D) : g ∈ OpenTuring.SetTheory.Coding.SetAssignments.assignments D := by
  apply (mem_universe _ _).mpr
  constructor
  · intro p hp s hs x hx
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_prod_iff.mp (subset_prod_of_mem_function fn p hp)
    exact ((((OpenTuring.SetTheory.Coding.SetAssignments.kpair_is_pair a b) s).mp hs).2 x hx).elim (fun e => e.symm ▸ ha) (fun e => e.symm ▸ hb)
  · intro x
    obtain ⟨y,e,unique⟩ := exists_unique_of_mem_function fn x.val x.property
    exact ⟨y,(at_iff_mem_kpair _ _ _).mpr e,fun z hit => unique z ((at_iff_mem_kpair _ _ _).mp hit)⟩

/-- A square root obtained by elementarity *inside* the larger reserve
stage remains coded-elementary on its smaller domain in the ambient
model, including its nonstandard formula codes. -/
theorem coded_from_reserve [TransitiveClass.ContainsOmega P] {d g : Pt} (fn : g ∈ d ^ d) (coded : CodedElementary d g) :
    CodedElementary d.val g.val :=
  ⟨assignment_of_function ((class_function_iff g d d).mp fn),(class_preservesSatisfaction_iff fn).mp coded.2⟩

private theorem class_value_at {g d t : Pt} (fn : g ∈ d ^ d) (inside : t ∈ d) :
    (value g t).val = value g.val t.val := by
  letI := IsFunction.of_mem ((class_function_iff g d d).mp fn)
  exact (value_of_entry ((class_entry_iff _ _ _).mp (function_value_entry fn inside))).symm

/-- The critical point and movement information on the real lower rank
also survives extraction of a stage-local factor. -/
theorem critical_factor_from_reserve [TransitiveClass.ContainsOmega P] {D c k : Pt} (factor : CriticalFactor D c k)
    (critIn : c ∈ D) (transitive : IsTransitive D.val) (level : (cumulativeLevel c).val = cumulativeLevel c.val)
    (contains : (cumulativeLevel c).val ⊆ D.val) : CriticalFactor D.val c.val k.val := by
  obtain ⟨ord,fn,coded,moves,below,rank⟩ := factor
  have order := (TransitiveClass.ordinal_iff c).mp ord
  refine ⟨order,(class_function_iff k D D).mp fn,coded_from_reserve fn coded,fun eq => moves ?_,?_,?_⟩
  · exact Subtype.ext ((class_value_at fn critIn).trans eq)
  · intro u hu
    let x : Pt := ⟨u,TransitiveClass.mem c.property hu⟩
    have here : x ∈ D := transitive.transitive c.val critIn u hu
    exact (class_value_at fn here).symm.trans (congrArg Subtype.val (below x hu))
  · intro u hu
    have ul : u ∈ (cumulativeLevel c).val := level.symm ▸ hu
    let x : Pt := ⟨u,TransitiveClass.mem (cumulativeLevel c).property ul⟩
    exact (class_value_at (t := x) fn (contains u ul)).symm.trans (congrArg Subtype.val (rank x ul))

end OpenTuring.Theory.I0.Iteration.InverseReflection
