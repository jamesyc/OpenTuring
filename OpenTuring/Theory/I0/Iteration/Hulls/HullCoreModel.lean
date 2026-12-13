module
public import OpenTuring.Theory.I0.Iteration.Hulls.HullCoreCollapse

public section


open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Classes (ConstructiblePoint class_zf)

namespace OpenTuring.Theory.I0.Iteration

open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.FirstOrder.MembershipFragment (Formula)
open OpenTuring.SetTheory.RelativeHierarchy
open OpenTuring.FirstOrder.MembershipFragment (lower closed_eval)

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

section Hull

variable {height κ W X U graph history square : V}
variable (w : Witness height κ W X U graph) (closed : OpenTuring.SetTheory.Rank.SuccClosed w.heightOrdinal.toOrdinal)
variable (clock : CarrierRangeClock X) (pairs : square ∈ (X ×ˢ X) ^ X) (onto : range square = X ×ˢ X)
variable (states : ∀ n ∈ (ω : V), IterationState height W X (znth history n))

include w closed clock pairs onto states

theorem Witness.hull_core_preserves_formulas :
    ∃ f : FixedHullPoint X history ≃ Subtype (CollapsedHullCore X history),
      (∀ p, HullCoreAt X history p.val.val (f p).val) ∧
      ∀ {k : Nat} (φ : Formula k) (params : Fin k → FixedHullPoint X history),
        φ.eval ((· ∈ ·) : ConstructiblePoint X → ConstructiblePoint X → Prop) (Subtype.val ∘ params) ↔ φ.eval (· ∈ ·) (f ∘ params) := by
  obtain ⟨collapse, reads, respects⟩ := w.hull_core_collapse_equiv closed clock pairs onto states
  let flatten : FixedHullPoint X history ≃ Subtype (FixedHullMember X history) :=
    { toFun := fun p => ⟨p.val.val, p.property⟩
      invFun := fun p => ⟨⟨p.val, p.property.constructible⟩, p.property⟩
      left_inv := by intro p; exact Subtype.ext (Subtype.ext rfl)
      right_inv := by intro p; exact Subtype.ext rfl }
  let f := flatten.trans collapse
  refine ⟨f, fun p => reads (flatten p), fun φ params => ?_⟩
  exact (w.fixed_hull_elementary closed clock pairs onto states φ params).symm.trans
    (Formula.eval_equiv f (fun a b => a.val.val ∈ b.val.val) (· ∈ ·)
      (fun a b => respects (flatten a) (flatten b)) φ params)

theorem Witness.hull_core_nonempty : Nonempty (Subtype (CollapsedHullCore X history)) := by
  have base := w.fixed_hull_contains_base closed clock pairs onto states X (mem_insert.mpr (.inl rfl))
  obtain ⟨x, reads, _⟩ := w.hull_core_at_unique closed clock pairs onto states base
  exact ⟨⟨x, X, reads⟩⟩

/-- The collapse of the fixed hull class satisfies ZF by elementarity. -/
theorem Witness.hull_core_zf :
    letI := w.hull_core_nonempty closed clock pairs onto states
    (Subtype (CollapsedHullCore X history))↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := by
  letI := class_zf X
  let Point := FixedHullPoint X history
  let Model := Subtype (CollapsedHullCore X history)
  obtain ⟨f, _, elementary⟩ := w.hull_core_preserves_formulas closed clock pairs onto states
  letI := w.hull_core_nonempty closed clock pairs onto states
  constructor
  intro σ belongs
  have source := (closed_eval (V := ConstructiblePoint X) σ).mpr (Theory.models (ConstructiblePoint X) 𝗭𝗙 belongs)
  have sourceArgs : Subtype.val ∘ (![] : Fin 0 → Point) = (![] : Fin 0 → ConstructiblePoint X) :=
    funext fun i => i.elim0
  have targetArgs : f ∘ (![] : Fin 0 → Point) = (![] : Fin 0 → Model) := funext fun i => i.elim0
  have transfer := elementary (lower σ id Empty.elim) (![] : Fin 0 → Point)
  rw [sourceArgs, targetArgs] at transfer
  exact (closed_eval (V := Model) σ).mp (transfer.mp source)

end Hull
end OpenTuring.Theory.I0.Iteration
