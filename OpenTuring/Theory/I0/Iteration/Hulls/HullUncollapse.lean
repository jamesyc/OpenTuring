module
public import OpenTuring.Theory.I0.Iteration.Hulls.HullCoreIdentification

public section


open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Classes (ConstructiblePoint)

namespace OpenTuring.Theory.I0.Iteration

open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.FirstOrder.MembershipFragment (Elementary)
open OpenTuring.SetTheory.RelativeHierarchy

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

section Hull

variable {height κ W X U graph history square : V}
variable (w : Witness height κ W X U graph) (closed : OpenTuring.SetTheory.Rank.SuccClosed w.heightOrdinal.toOrdinal)
variable (clock : CarrierRangeClock X) (pairs : square ∈ (X ×ˢ X) ^ X) (onto : range square = X ×ˢ X)
variable (states : ∀ n ∈ (ω : V), IterationState height W X (znth history n))

include w closed clock pairs onto states

/-- The inverse collapse is an elementary embedding of the constructible
model onto the union of the fixed hulls, represented by its exact graph. -/
theorem Witness.hull_uncollapse : ∃ e : ConstructiblePoint X ≃ FixedHullPoint X history,
    Elementary ((· ∈ ·) : ConstructiblePoint X → ConstructiblePoint X → Prop) (Subtype.val ∘ e) ∧
    ∀ p, HullCoreAt X history (e p).val.val p.val := by
  obtain ⟨f, reads, elementary⟩ := w.hull_core_preserves_formulas closed clock pairs onto states
  have identifies := w.identify_hull_core closed clock pairs onto states
  let i : ConstructiblePoint X ≃ Subtype (CollapsedHullCore X history) :=
    { toFun := fun p => ⟨p.val, (identifies p.val).mpr p.property⟩
      invFun := fun p => ⟨p.val, (identifies p.val).mp p.property⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Subtype.ext rfl }
  let e := i.trans f.symm
  have atF (p : ConstructiblePoint X) : f (e p) = i p := f.apply_symm_apply (i p)
  refine ⟨e, ?_, fun p => ?_⟩
  · intro n φ params
    have transfer := elementary φ (e ∘ params)
    have target : f ∘ (e ∘ params) = i ∘ params := funext fun j => atF (params j)
    rw [target] at transfer
    exact (OpenTuring.FirstOrder.MembershipFragment.Formula.eval_equiv i ((· ∈ ·) : ConstructiblePoint X → ConstructiblePoint X → Prop) (· ∈ ·) (fun _ _ => Iff.rfl)
      φ params).trans transfer.symm
  · have edge := reads (e p)
    rw [atF p] at edge
    exact edge

theorem Witness.hull_uncollapse_fixes_carrier {e : ConstructiblePoint X ≃ FixedHullPoint X history}
    (reads : ∀ p, HullCoreAt X history (e p).val.val p.val)
    {p : ConstructiblePoint X} (inside : p.val ∈ insert X X) : (e p).val = p := by
  let inHull := w.fixed_hull_contains_base closed clock pairs onto states
  let q : FixedHullPoint X history := e p
  let point : FixedHullPoint X history := ⟨p, inHull p.val inside⟩
  let r := e.symm point
  have known : (e r).val = p := congrArg Subtype.val (e.apply_symm_apply point)
  have evaluated : HullCoreAt X history p.val r.val := by
    simpa only [known] using reads r
  have same : r = p := Subtype.ext (w.hull_core_fixes_carrier closed clock pairs onto states inside evaluated)
  simpa only [same] using known

theorem Witness.hull_uncollapse_iff {e : ConstructiblePoint X ≃ FixedHullPoint X history}
    (reads : ∀ p, HullCoreAt X history (e p).val.val p.val) (a : ConstructiblePoint X) (p : V) :
    HullCoreAt X history p a.val ↔ p = (e a).val.val := by
  constructor
  · intro edge
    have belongs := Collapse.LocalCollapseAt.source edge
    let q : FixedHullPoint X history := ⟨⟨p, belongs.constructible⟩, belongs⟩
    let b := e.symm q
    have lifted : e b = q := e.apply_symm_apply q
    have readB : HullCoreAt X history p b.val := by
      simpa only [lifted] using reads b
    have same : a = b := Subtype.ext ((w.hull_core_at_unique closed clock pairs onto states belongs).unique edge readB)
    rw [same, lifted]
  · rintro rfl
    exact reads a

end Hull

/-- Fixing a set pointwise also fixes every constructible subset of it. -/
theorem fixes_subsets_of_fixed_set {X : V} [(ConstructiblePoint X)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    {e : ConstructiblePoint X → ConstructiblePoint X} (elementary : Elementary ((· ∈ ·) : ConstructiblePoint X → ConstructiblePoint X → Prop) e)
    (B : ConstructiblePoint X) (fixed : e B = B) (each : ∀ p ∈ B, e p = p)
    (A : ConstructiblePoint X) (sub : A ⊆ B) : e A = A := by
  have mapped : e A ⊆ e B :=
    (SetTheoryMap.relation elementary Subset.defined_isSubsetOf ![A, B]).mp sub
  rw [fixed] at mapped
  apply mem_ext_iff.mpr
  intro p
  by_cases inB : p ∈ B
  ·
    have read := elementary.mem_iff p A
    rw [each p inB] at read
    exact read.symm
  · exact ⟨fun h => (inB (mapped _ h)).elim, fun h => (inB (sub _ h)).elim⟩

end OpenTuring.Theory.I0.Iteration
