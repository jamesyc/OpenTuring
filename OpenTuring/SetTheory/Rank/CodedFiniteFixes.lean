module
public import OpenTuring.SetTheory.Rank.CodedLevels
public import OpenTuring.SetTheory.Rank.FiniteRigidity
public import Foundation.FirstOrder.SetTheory.BST.BST
public import Foundation.FirstOrder.SetTheory.Basic.Misc
public import Foundation.FirstOrder.SetTheory.Z.Z
public import OpenTuring.SetTheory.Coding.AssignmentCode
public import OpenTuring.SetTheory.Coding.SetAssignments
public import OpenTuring.SetTheory.Coding.FoundationOperations
public import OpenTuring.SetTheory.Rank.CodedFiniteTraces
public import OpenTuring.SetTheory.Rank.CodedFiniteTraceFormulas
public import OpenTuring.SetTheory.Rank.CodedWitness
public import Init.Classical
public import Init.Prelude
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Logic.Embedding.Basic
public import Mathlib.Order.Basic

@[expose] public section

open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory
namespace OpenTuring.SetTheory.RankStatement
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Coding.AssignmentCode
open OpenTuring.SetTheory.Rank (cumulativeLevel cumulativeLevel_defined mem_cumulativeLevel cumulativeLevel_mono)

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

local notation "E" => (fun (x y : V) => x ∈ y)
local notation "Point" => Domain E

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
private theorem sparePoint {D : V} (points : Fin 4 ↪ Point D) (a b c : Point D) :
    ∃ spare : Point D, spare ≠ a ∧ spare ≠ b ∧ spare ≠ c := by
  classical
  by_contra none
  have incl : Finset.univ.image points ⊆ ({a, b, c} : Finset (Point D)) := by
    intro p hp
    by_contra absent
    exact none ⟨p, fun h => absent (by simp [h]), fun h => absent (by simp [h]), fun h => absent (by simp [h])⟩
  have bound := (Finset.card_le_card incl).trans Finset.card_le_three
  rw [Finset.card_image_of_injective _ points.injective] at bound
  simpa using bound

private theorem fragment_of_truth {D j U C : V} (w : Witness D j U C) (transitive : IsTransitive D)
    (closed : ∀ {x z : V}, x ∈ D → z ⊆ x → z ∈ D)
    (points : Fin 4 ↪ Point D) {f : Map D} (code : Encodes E D j f) : OpenTuring.SetTheory.Rank.RankMapLaws f := by
  classical
  have spare (x y : Point D) := sparePoint points x y y
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y
    have atom := Trace.atom (C := C) w.truth x y
    obtain ⟨s, sx, sy, _⟩ := spare x y
    have invariant := Trace.independent_relation E sx.symm sy.symm
    exact ⟨fun h => atom.transfer w.identity code h,
      fun h => Classical.byContradiction fun no =>
        (Trace.neg (C := C) w.truth s atom invariant).transfer w.identity code no h⟩
  · intro x y sub
    obtain ⟨i, ix, iy, _⟩ := spare x y
    obtain ⟨s, sx, sy, si⟩ := sparePoint points x y i
    exact (Trace.subset w.truth transitive x y i s ix.symm iy.symm si.symm sx.symm sy.symm).transfer w.identity code sub
  · intro x shape
    obtain ⟨i, ix, _, _⟩ := spare x x
    obtain ⟨s, sx, si, _⟩ := spare x i
    have emptyInside := (Trace.empty w.truth x i s ix.symm si.symm sx.symm).transfer w.identity code
      (fun z => shape.symm ▸ (not_mem_empty (x := z.val)))
    apply mem_ext_iff.mpr
    intro z
    exact ⟨fun present => (emptyInside ⟨z, transitive.transitive _ (f x).property z present⟩ present).elim,
      fun present => (not_mem_empty present).elim⟩
  · intro x y shape
    have different : x ≠ y := by
      intro same
      subst y
      have contained : x.val ∈ ℘ x.val := mem_power_iff.mpr (subset_refl x.val)
      rw [← shape] at contained
      exact mem_irrefl x.val contained
    obtain ⟨i, ix, iy, _⟩ := spare x y
    obtain ⟨s, sx, sy, si⟩ := sparePoint points x y i
    have powers := (Trace.relative_power w.truth transitive x y i s different ix.symm iy.symm si.symm sx.symm sy.symm)
      |>.transfer w.identity code (fun z => shape.symm ▸ mem_power_iff)
    apply mem_ext_iff.mpr
    intro z
    rw [mem_power_iff]
    constructor
    · intro hz
      exact (powers ⟨z, transitive.transitive _ (f y).property z hz⟩).mp hz
    · intro hz
      exact (powers ⟨z, closed (f x).property hz⟩).mpr hz

/-- A decoded map on an internally finite level is the identity when the
domain has enough distinct labels for the membership and power formulas.
The induction is over the model's own natural numbers. -/
theorem Witness.no_finite_level {D j U C : V} (w : Witness D j U C) (α : Ordinal V)
    (shape : D = cumulativeLevel (α : V)) (points : Fin 4 ↪ Point D) : (α : V) ∉ (ω : V) := by
  intro finite
  let ops := OpenTuring.SetTheory.Coding.FoundationOperations.setOperations (V := V)
  obtain ⟨f, code⟩ := (is_map_iff_encodes ops).mp ((w.truth.codes j).mp w.moved.2)
  have transitive : IsTransitive D := shape.symm ▸ OpenTuring.SetTheory.Rank.level_transitive α
  have closed {x z : V} (hx : x ∈ D) (sub : z ⊆ x) : z ∈ D := by
    obtain ⟨β, earlier, bound⟩ := (mem_cumulativeLevel α).mp (shape ▸ hx)
    exact shape.symm ▸ (mem_cumulativeLevel α).mpr ⟨β, earlier, subset_trans sub bound⟩
  let laws := fragment_of_truth w transitive closed points code
  have fixed (x : Point D) : At E j x.val x.val ↔ f x = x :=
    (code.at_iff x x.val).trans ⟨Subtype.ext, congrArg Subtype.val⟩
  have defined : ℒₛₑₜ-predicate[V] (fun x => At E j x x) := by
    have edge := OpenTuring.SetTheory.Coding.SetAssignments.At_definable (V := V)
    definability
  have identity := laws.identity_of_finite α shape defined fixed finite
  obtain ⟨p, hp, moved, _⟩ := w.moved.1
  exact moved ((fixed ⟨p, hp⟩).mpr (identity ⟨p, hp⟩))

end OpenTuring.SetTheory.RankStatement
