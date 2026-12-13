module
public import OpenTuring.SetTheory.Graphs.Multimap
public import Foundation.FirstOrder.SetTheory.ZF.ZF
public import Foundation.FirstOrder.SetTheory.FunctionSet

/-! Fibers and the functions they determine in the model's own sets. -/

@[expose] public section
namespace OpenTuring.SetTheory.Graph
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

noncomputable def fiber (R U x : V) : V := {y ∈ U ; ⟨x,y⟩ₖ ∈ R}

@[simp] theorem mem_fiber (R U x y : V) :
    y ∈ fiber R U x ↔ y ∈ U ∧ ⟨x,y⟩ₖ ∈ R := by
  simp [fiber]

theorem fiber_definable (R U : V) : ℒₛₑₜ-function₁ (fiber R U) := by
  suffices ℒₛₑₜ-relation (fun y x : V => ∀ z, z ∈ y ↔ z ∈ U ∧ ⟨x,z⟩ₖ ∈ R) by
    exact this.of_iff fun v => by
      change (v 0 = fiber R U (v 1)) ↔ _
      simp only [mem_ext_iff, mem_fiber]
  definability

/-- Replacement constructs the graph of a definable function. This interface
keeps the resulting object a set even in a nonstandard or ill-founded model. -/
theorem functionGraph_exists (D B : V) (f : V → V) (definable : ℒₛₑₜ-function₁ f)
    (bounded : ∀ x ∈ D, f x ∈ B) :
    ∃ g ∈ B ^ D, ∀ x y, ⟨x,y⟩ₖ ∈ g ↔ x ∈ D ∧ y = f x := by
  have pairDef : ℒₛₑₜ-function₁ (fun x => ⟨x,f x⟩ₖ) := by definability
  let g := repl (fun x => ⟨x,f x⟩ₖ) pairDef D
  have member (x y : V) : ⟨x,y⟩ₖ ∈ g ↔ x ∈ D ∧ y = f x := by
    rw [repl_spec]
    constructor
    · rintro ⟨z, hz, eq⟩
      obtain ⟨rfl, hy⟩ := kpair_iff.mp eq
      exact ⟨hz, hy⟩
    · rintro ⟨hx, rfl⟩
      exact ⟨x, hx, rfl⟩
  refine ⟨g, mem_function.intro ?_ ?_, member⟩
  · intro p hp
    obtain ⟨x, hx, rfl⟩ := (repl_spec pairDef).mp hp
    exact kpair_mem_iff.mpr ⟨hx, bounded x hx⟩
  · intro x hx
    exact ⟨f x, (member x (f x)).mpr ⟨hx, rfl⟩,
      fun y hy => (member x y).mp hy |>.2⟩

/-- Pairwise disjoint nonempty fibers inject their index set into a power set.
The function sends an index to its entire fiber; it selects no fiber element. -/
theorem cardLE_power_of_disjoint_fibers {D U R : V}
    (total : ∀ x ∈ D, ∃ y ∈ U, ⟨x,y⟩ₖ ∈ R)
    (disjoint : ∀ x ∈ D, ∀ z ∈ D, ∀ y ∈ U,
      ⟨x,y⟩ₖ ∈ R → ⟨z,y⟩ₖ ∈ R → x = z) : D ≤# ℘ U := by
  obtain ⟨g, hg, member⟩ := functionGraph_exists D (℘ U) (fiber R U)
    (fiber_definable R U) (fun x _ => mem_power_iff.mpr fun y hy => (mem_fiber R U x y).mp hy |>.1)
  refine ⟨g, hg, fun x z y hxy hzy => ?_⟩
  obtain ⟨hx, hfx⟩ := (member x y).mp hxy
  obtain ⟨hz, hfz⟩ := (member z y).mp hzy
  obtain ⟨u, hu, hxu⟩ := total x hx
  have equal : fiber R U x = fiber R U z := hfx.symm.trans hfz
  have hzu : ⟨z,u⟩ₖ ∈ R := by
    have mem := (mem_fiber R U x u).mpr ⟨hu, hxu⟩
    rw [equal] at mem
    exact (mem_fiber R U z u).mp mem |>.2
  exact disjoint x hx z hz u hu hxu hzu

theorem cardLE_power_of_definable_fibers {D U : V} {R : V → V → Prop}
    (definable : ℒₛₑₜ-relation R)
    (total : ∀ x ∈ D, ∃ y ∈ U, R x y)
    (disjoint : ∀ x ∈ D, ∀ z ∈ D, ∀ y ∈ U, R x y → R z y → x = z) :
    D ≤# ℘ U := by
  let g := {p ∈ D ×ˢ U ; R (kpair.π₁ p) (kpair.π₂ p)}
  have member (x y : V) : ⟨x,y⟩ₖ ∈ g ↔ x ∈ D ∧ y ∈ U ∧ R x y := by
    simp only [g, mem_sep_iff, kpair_mem_iff, kpair.π₁_kpair, kpair.π₂_kpair]
    exact and_assoc
  apply cardLE_power_of_disjoint_fibers (D := D) (U := U) (R := g)
  · intro x hx
    obtain ⟨y, hy, hxy⟩ := total x hx
    exact ⟨y, hy, (member x y).mpr ⟨hx, hy, hxy⟩⟩
  · intro x hx z hz y hy hxy hzy
    exact disjoint x hx z hz y hy ((member x y).mp hxy).2.2 ((member z y).mp hzy).2.2

/-- Singleton fibers on a named part yield an actual internal function graph
by Separation, without applying Choice to the family of fibers. -/
theorem function_of_unique_fibers {D R : V}
    (total : ∀ x ∈ D, ∃ y ∈ D, ⟨x,y⟩ₖ ∈ R)
    (unique : ∀ x ∈ D, ∀ y ∈ D, ∀ z ∈ D,
      ⟨x,y⟩ₖ ∈ R → ⟨x,z⟩ₖ ∈ R → y = z) :
    ∃ g ∈ D ^ D, ∀ x y, ⟨x,y⟩ₖ ∈ g ↔ x ∈ D ∧ y ∈ D ∧ ⟨x,y⟩ₖ ∈ R := by
  let g := R ∩ (D ×ˢ D)
  have member (x y : V) : ⟨x,y⟩ₖ ∈ g ↔ x ∈ D ∧ y ∈ D ∧ ⟨x,y⟩ₖ ∈ R := by
    simp only [g, mem_inter_iff, kpair_mem_iff]
    tauto
  refine ⟨g, mem_function.intro (fun p hp => (mem_inter_iff.mp hp).2) ?_, member⟩
  intro x hx
  obtain ⟨y, hy, hxy⟩ := total x hx
  refine ⟨y, (member x y).mpr ⟨hx, hy, hxy⟩, fun z hz => ?_⟩
  obtain ⟨_, hz, hxz⟩ := (member x z).mp hz
  exact unique x hx z hz y hy hxz hxy

end OpenTuring.SetTheory.Graph
