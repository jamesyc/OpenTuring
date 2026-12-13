module
public import OpenTuring.Theory.I0.Iteration.Limit.AmbientCollapseModel
public import OpenTuring.Theory.I0.Iteration.Limit.AmbientElementarity

public section

open OpenTuring.SetTheory.Classes (base_in_class)

open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Classes (ConstructiblePoint class_zf)

namespace OpenTuring.Theory.I0.Iteration

open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.FirstOrder.MembershipFragment (Formula)
open OpenTuring.SetTheory.RelativeHierarchy
open OpenTuring.FirstOrder.MembershipFragment (lower closed_eval)
open OpenTuring.SetTheory.Collapse (InternallyWellFounded)

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem Witness.ambient_collapsed_nonempty {height κ W X U graph history square : V}
    (w : Witness height κ W X U graph) (closed : OpenTuring.SetTheory.Rank.SuccClosed w.heightOrdinal.toOrdinal)
    (clock : CarrierRangeClock X) (pairs : square ∈ (X ×ˢ X) ^ X) (onto : range square = X ×ˢ X)
    (states : ∀ n ∈ (ω : V), IterationState height W X (znth history n))
    (wellFounded : ∀ A : V, (∀ r ∈ A, AmbientLimitNode X history r) →
      InternallyWellFounded A (AmbientCompare (fun a b : V => a ∈ b) X history)) :
    Nonempty (Subtype (AmbientCollapsed X history)) := by
  obtain ⟨point, atPoint, _⟩ := w.ambient_limit_map_at closed clock pairs onto states zero_mem_ω (base_in_class X)
  obtain ⟨x, reads, _⟩ := w.ambient_collapseAt_exists_unique closed clock pairs onto states wellFounded atPoint.1
  exact ⟨⟨x, point, reads⟩⟩

/-- The transitive collapse of the internally well-founded direct
limit satisfies every axiom of ZF, including the axiom schemata. -/
theorem Witness.ambient_collapsed_zf {height κ W X U graph history square : V}
    (w : Witness height κ W X U graph) (closed : OpenTuring.SetTheory.Rank.SuccClosed w.heightOrdinal.toOrdinal)
    (clock : CarrierRangeClock X) (pairs : square ∈ (X ×ˢ X) ^ X) (onto : range square = X ×ˢ X)
    (states : ∀ n ∈ (ω : V), IterationState height W X (znth history n))
    (wellFounded : ∀ A : V, (∀ r ∈ A, AmbientLimitNode X history r) →
      InternallyWellFounded A (AmbientCompare (fun a b : V => a ∈ b) X history)) :
    letI := w.ambient_collapsed_nonempty closed clock pairs onto states wellFounded
    (Subtype (AmbientCollapsed X history))↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := by
  letI := class_zf X
  let Point := AmbientLimitPoint X history
  let Model := Subtype (AmbientCollapsed X history)
  obtain ⟨f, _, preserves⟩ := w.ambient_collapse_equiv closed clock pairs onto states wellFounded
  letI := w.ambient_collapsed_nonempty closed clock pairs onto states wellFounded
  constructor
  intro σ belongs
  let formula := lower σ id Empty.elim
  have source := (closed_eval (V := ConstructiblePoint X) σ).mpr (Theory.models (ConstructiblePoint X) 𝗭𝗙 belongs)
  have atLimit := (w.ambient_limit_eval_iff closed clock pairs onto states formula 0 zero_mem_ω
    (![] : Fin 0 → ConstructiblePoint X) (![] : Fin 0 → Point) (fun i => i.elim0)).mp source
  have transferred := (Formula.eval_equiv f (ambientLimitMem X history) (fun a b : Model => a ∈ b)
    preserves formula (![] : Fin 0 → Point)).mp atLimit
  have empty : f ∘ (![] : Fin 0 → Point) = (![] : Fin 0 → Model) := funext fun i => i.elim0
  rw [empty] at transferred
  exact (closed_eval (V := Model) σ).mp transferred

end OpenTuring.Theory.I0.Iteration
