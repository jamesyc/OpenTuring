module
public import OpenTuring.Theory.I0.Iteration.Limit.AmbientLimit

public section

open OpenTuring.SetTheory.Classes (stage_in_class stages_transitive)

open OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory
namespace OpenTuring.Theory.I0.Iteration

open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.RelativeHierarchy
open OpenTuring.SetTheory.Collapse (InternallyWellFounded InternallyExtensional MostowskiCollapse mostowski_collapse)

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

local notation "E" => (fun (x y : V) => x ∈ y)

theorem ambient_membership_definable (X history : V) : ℒₛₑₜ-relation[V] (AmbientCompare E X history) := by
  have memDef : ℒₛₑₜ-relation[V] E via “x y. x ∈ y” := .mk fun v => by simp
  letI := (ambientCompare_defines memDef).to_definable
  exact DefinableRel₄.comp (P := AmbientCompare E) (DefinableFunction.const X) (DefinableFunction.const history)
    (DefinableFunction.projection 0) (DefinableFunction.projection 1)

/-- A predecessor-closed set around any set of nodes computes a local collapse
as soon as the full limit is known to be internally well-founded. -/
theorem Witness.ambient_local_collapse {height κ W X U graph history square B : V}
    (w : Witness height κ W X U graph) (closed : OpenTuring.SetTheory.Rank.SuccClosed w.heightOrdinal.toOrdinal)
    (clock : CarrierRangeClock X) (pairs : square ∈ (X ×ˢ X) ^ X) (onto : range square = X ×ˢ X)
    (states : ∀ n ∈ (ω : V), IterationState height W X (znth history n))
    (wellFounded : ∀ A : V, (∀ r ∈ A, AmbientLimitNode X history r) → InternallyWellFounded A (AmbientCompare E X history))
    (nodes : ∀ p ∈ B, AmbientLimitNode X history p) :
    ∃ A values g : V, B ⊆ A ∧ (∀ r ∈ A, AmbientLimitNode X history r) ∧
      (∀ r ∈ A, ∀ s, AmbientLimitNode X history s → AmbientCompare E X history s r → s ∈ A) ∧
      MostowskiCollapse A (AmbientCompare E X history) values g := by
  obtain ⟨β, bound, maps, system, reads, fixed⟩ := w.ambient_stage_diagram_covers closed clock pairs onto states
    (fun z hz => (nodes z hz).1)
  let S := OpenTuring.SetTheory.Classes.relativeConstructibleStage X β.val
  let A := carrierLimitNodes S maps
  have inside (r : V) (hr : r ∈ A) : r ∈ CarrierPairs S := carrierLimitNodes_subset _ _ r hr
  have global (r : V) (hr : r ∈ A) : AmbientLimitNode X history r :=
    (w.ambient_limit_node_iff_bounded closed clock pairs onto states β reads fixed (inside r hr)).mpr hr
  have comparison (r : V) (hr : r ∈ A) (s : V) (hs : s ∈ A) :
      AmbientCompare E X history r s ↔ CarrierCompare E S maps r s :=
    w.ambient_compare_iff_stage closed clock pairs onto states β reads (inside r hr) (inside s hs)
  have extensional : InternallyExtensional A (AmbientCompare E X history) := by
    intro r hr s hs same
    apply carrierLimit_extensional system (stages_transitive X β) r hr s hs
    intro t ht
    exact (comparison t ht r hr).symm.trans ((same t ht).trans (comparison t ht s hs))
  obtain ⟨values, g, collapse⟩ := mostowski_collapse A (AmbientCompare E X history)
    (ambient_membership_definable X history) (wellFounded A global) extensional
  refine ⟨A, values, g, fun p hp =>
    (w.ambient_limit_node_iff_bounded closed clock pairs onto states β reads fixed (bound p hp)).mp (nodes p hp),
    global, ?_, collapse⟩
  intro r hr s hs below
  have inStage := ambient_compare_stays_in_stage (R := E) states (stage_in_class X β) fixed
    (fun x y mem hy => (stages_transitive X β).transitive y hy x mem) (inside r hr) below
  exact (w.ambient_limit_node_iff_bounded closed clock pairs onto states β reads fixed inStage).mp hs

end OpenTuring.Theory.I0.Iteration
