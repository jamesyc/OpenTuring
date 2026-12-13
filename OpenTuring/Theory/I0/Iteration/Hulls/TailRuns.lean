module
public import OpenTuring.Theory.I0.Iteration.Hulls.StableHullIteration

public section

open OpenTuring.SetTheory.Classes (RelativeConstructible class_mem)

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Classes (TransitiveClass)
open OpenTuring.SetTheory.Classes (ConstructiblePoint)

namespace OpenTuring.Theory.I0.Iteration

open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.RelativeHierarchy

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Two hull traces compare when their values compare at all sufficiently
late times. The hulls and starting times may be different. -/
@[expose] def TailValueCompare (R : V → V → Prop) (f g : V) : Prop :=
  ∃ start ∈ (ω : V), ∀ n ∈ (ω : V), start ⊆ n → R (znth f n) (znth g n)

def tailValueCompareDef (relation : SetTheorySemisentence 2) : SetTheorySemisentence 2 :=
  “f g. ∃ N, !isω N ∧ ∃ start ∈ N, ∀ n ∈ N, !isSubsetOf start n →
    ∃ a b, !znth.dfn a f n ∧ !znth.dfn b g n ∧ !relation a b”

theorem tailValueCompare_defines {R : V → V → Prop} {relation : SetTheorySemisentence 2}
    (defined : ℒₛₑₜ-relation[V] R via relation) : ℒₛₑₜ-relation[V] (TailValueCompare R) via tailValueCompareDef relation :=
  .mk fun v => by simp [tailValueCompareDef, TailValueCompare, ω.defined.iff, Subset.defined_isSubsetOf.iff,
    znth.defined.iff, defined.iff, Matrix.comp_vecCons', Function.comp_def, Matrix.vec_single_eq_const]

section Constructible

variable {X : V} [(ConstructiblePoint X)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
local notation "Point" => ConstructiblePoint X

private theorem class_function_value {A B g x : Point} (fn : g ∈ B ^ A) (inside : x ∈ A) :
    (value g x).val = value g.val x.val := by
  obtain ⟨y, _, edge⟩ := exists_of_mem_function fn x inside
  have rawFunction := (class_function_iff g A B).mp fn
  letI := IsFunction.of_mem fn
  letI := IsFunction.of_mem rawFunction
  rw [OpenTuring.SetTheory.Graphs.value_of_entry edge, OpenTuring.SetTheory.Graphs.value_of_entry ((class_entry_iff g x y).mp edge)]

private theorem natural_point (n : V) (inside : n ∈ (ω : V)) : ∃ i : Point, i.val = n ∧ i ∈ (ω : Point) := by
  have member : n ∈ (ω : Point).val := ((TransitiveClass.omega_val (P := RelativeConstructible X) TransitiveClass.ContainsOmega.omega_mem)).symm ▸ inside
  exact ⟨⟨n, class_mem (ω : Point).property member⟩, rfl, member⟩

theorem CarrierRun.ambient_of_tail {H maps start initial trace : Point}
    (run : CarrierRun H maps start initial trace)
    (functions : ∀ n ∈ (ω : Point), start ⊆ n → znth maps n ∈ H ^ H) :
    CarrierRun H.val maps.val start.val initial.val trace.val := by
  refine ⟨(class_seq_iff trace).mp run.sequence, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← class_lh_val, run.length, (TransitiveClass.omega_val TransitiveClass.ContainsOmega.omega_mem)]
  · exact class_range_val trace ▸ (TransitiveClass.subset_iff (range trace) H).mp run.inCarrier
  · have zero : (0 : Point).val = (0 : V) := TransitiveClass.ofNat_val 0
    simpa only [class_znth_val, zero] using congrArg Subtype.val run.first
  · intro i hi early
    obtain ⟨n, rfl, hn⟩ := natural_point (X := X) i hi
    have stays := run.before n hn (fun h => early ((TransitiveClass.subset_iff start n).mp h))
    simpa only [class_znth_val, TransitiveClass.succ_val] using congrArg Subtype.val stays
  · intro i hi late
    obtain ⟨n, rfl, hn⟩ := natural_point (X := X) i hi
    have later := (TransitiveClass.subset_iff start n).mpr late
    have moves := congrArg Subtype.val (run.after n hn later)
    rw [class_function_value (functions n hn later) (run.value_mem hn)] at moves
    simpa only [class_znth_val, TransitiveClass.succ_val] using moves

theorem tailValueCompare_iff_ambient {R : Point → Point → Prop} {E : V → V → Prop}
    (reads : ∀ a b, R a b ↔ E a.val b.val) (f g : Point) :
    TailValueCompare R f g ↔ TailValueCompare E f.val g.val := by
  constructor
  · rintro ⟨n, hn, later⟩
    refine ⟨n.val, (TransitiveClass.omega_val (P := RelativeConstructible X) TransitiveClass.ContainsOmega.omega_mem) ▸ (show n.val ∈ (ω : Point).val from hn), fun i hi before => ?_⟩
    obtain ⟨m, rfl, hm⟩ := natural_point (X := X) i hi
    simpa only [class_znth_val] using (reads (znth f m) (znth g m)).mp (later m hm ((TransitiveClass.subset_iff n m).mpr before))
  · rintro ⟨n, hn, later⟩
    obtain ⟨start, rfl, inside⟩ := natural_point (X := X) n hn
    refine ⟨start, inside, fun m hm before => (reads (znth f m) (znth g m)).mpr ?_⟩
    have nat : m.val ∈ (ω : V) := (TransitiveClass.omega_val (P := RelativeConstructible X) TransitiveClass.ContainsOmega.omega_mem) ▸ (show m.val ∈ (ω : Point).val from hm)
    simpa only [class_znth_val] using later m.val nat ((TransitiveClass.subset_iff start m).mp before)

end Constructible
end OpenTuring.Theory.I0.Iteration
