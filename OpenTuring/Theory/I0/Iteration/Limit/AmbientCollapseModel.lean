module
public import OpenTuring.Theory.I0.Iteration.Limit.AmbientCollapse
public import OpenTuring.SetTheory.Collapse.LocalCollapses

public section

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Classes (TransitiveClass)
namespace OpenTuring.Theory.I0.Iteration

open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Coding.SetAssignments (at_defines at_iff_mem_kpair)
open OpenTuring.SetTheory.Graphs (atDef)
open OpenTuring.SetTheory.Collapse (MostowskiCollapse InternallyWellFounded LocalCollapseAt)

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

local notation "E" => (fun (x y : V) => x ∈ y)

private def ambientMembershipDef : SetTheorySemisentence 4 := ambientCompareDef (“x y. x ∈ y”)

private theorem ambientMembership_defines : ℒₛₑₜ-relation₄[V] (AmbientCompare E) via ambientMembershipDef :=
  ambientCompare_defines (.mk fun v => by simp)

private def collapseGraphDef : SetTheorySemisentence 5 :=
  “X history A values g. !IsTransitive.dfn values ∧ !OpenTuring.SetTheory.Graphs.functionGraph g values A ∧ !range.dfn values g ∧
    ∀ a b x y, !atDef g a x → !atDef g b y →
      ((a = b ↔ x = y) ∧ (!ambientMembershipDef X history a b ↔ x ∈ y))”

private theorem collapseGraph_defines :
    Defined (fun v : Fin 5 → V => MostowskiCollapse (v 2) (AmbientCompare E (v 0) (v 1)) (v 3) (v 4)) collapseGraphDef :=
  .mk fun v => by
    simp [collapseGraphDef, IsTransitive.defined.iff, OpenTuring.SetTheory.Graphs.functionGraph_defines.iff, range.defined.iff,
      at_defines.iff, at_iff_mem_kpair, ambientMembership_defines.iff,
      Matrix.comp_vecCons', Function.comp_def, Matrix.vec_single_eq_const]
    exact ⟨fun ⟨transitive, fn, onto, reflects⟩ => ⟨transitive, fn, onto.symm, reflects⟩,
      fun h => ⟨h.transitive, h.function, h.onto.symm, h.reflects⟩⟩

/-- The full collapse is described by agreement on predecessor-closed
set domains. Its graph is definable in the ambient model. -/
@[expose] def AmbientCollapseAt (X history p x : V) : Prop :=
  LocalCollapseAt (AmbientLimitNode X history) (AmbientCompare E X history) p x

def ambientCollapseAtDef : SetTheorySemisentence 4 :=
  “X history p x. ∃ A values g, (∀ r ∈ A, !ambientLimitNodeDef X history r) ∧
    (∀ r ∈ A, ∀ s, !ambientLimitNodeDef X history s → !ambientMembershipDef X history s r → s ∈ A) ∧
    !collapseGraphDef X history A values g ∧ !atDef g p x”

theorem ambientCollapseAt_defines : ℒₛₑₜ-relation₄[V] AmbientCollapseAt via ambientCollapseAtDef :=
  .mk fun v => by simp [ambientCollapseAtDef, AmbientCollapseAt, LocalCollapseAt, ambientLimitNode_defines.iff,
    ambientMembership_defines.iff, collapseGraph_defines.iff, at_defines.iff, at_iff_mem_kpair,
    Matrix.comp_vecCons', Function.comp_def, Matrix.vec_single_eq_const]

theorem AmbientCollapseAt.node {X history p x : V} (reads : AmbientCollapseAt X history p x) :
    AmbientLimitNode X history p := by
  obtain ⟨A, values, g, nodes, _, collapse, entry⟩ := reads
  exact nodes p (mem_of_mem_functions collapse.function entry).1

@[expose] def AmbientCollapsed (X history x : V) : Prop := ∃ p, AmbientCollapseAt X history p x

instance (X history : V) : TransitiveClass (AmbientCollapsed X history) where
  mem := by
    intro x y present member
    obtain ⟨p, A, values, g, nodes, closed, collapse, entry⟩ := present
    have xIn := (mem_of_mem_functions collapse.function entry).2
    have yIn := collapse.transitive.transitive x xIn y member
    obtain ⟨q, qEntry⟩ := mem_range_iff.mp (collapse.onto.symm ▸ yIn)
    exact ⟨q, A, values, g, nodes, closed, collapse, qEntry⟩
  defined := by
    have defn := (ambientCollapseAt_defines (V := V)).to_definable
    have value : (ℒₛₑₜ).Definable (fun v : Fin 2 → V => AmbientCollapseAt X history (v 0) (v 1)) :=
      DefinableRel₄.comp (P := AmbientCollapseAt) (DefinableFunction.const X) (DefinableFunction.const history)
        (DefinableFunction.projection 0) (DefinableFunction.projection 1)
    exact Definable.exs (R := fun v p => AmbientCollapseAt X history p (v 0)) value

section Collapse

variable {height κ W X U graph history square : V}
variable (w : Witness height κ W X U graph) (closed : OpenTuring.SetTheory.Rank.SuccClosed w.heightOrdinal.toOrdinal)
variable (clock : CarrierRangeClock X) (pairs : square ∈ (X ×ˢ X) ^ X) (onto : range square = X ×ˢ X)
variable (states : ∀ n ∈ (ω : V), IterationState height W X (znth history n))
variable (wellFounded : ∀ A : V, (∀ r ∈ A, AmbientLimitNode X history r) → InternallyWellFounded A (AmbientCompare (fun a b : V => a ∈ b) X history))

include w closed clock pairs onto states wellFounded

theorem Witness.ambient_collapseAt_exists_unique {p : V} (hp : AmbientLimitNode X history p) :
    ∃! x, AmbientCollapseAt X history p x :=
  Collapse.local_collapse_at_unique wellFounded
    (fun _ nodes => w.ambient_local_collapse closed clock pairs onto states wellFounded nodes) hp

theorem Witness.ambient_collapseAt_reflects {p q x y : V}
    (left : AmbientCollapseAt X history p x) (right : AmbientCollapseAt X history q y) :
    (p = q ↔ x = y) ∧ (AmbientCompare E X history p q ↔ x ∈ y) :=
  Collapse.local_collapse_at_reflects wellFounded
    (fun _ nodes => w.ambient_local_collapse closed clock pairs onto states wellFounded nodes) left right

/-- The collapse identifies the ambient direct limit with its
transitive class of values whenever the limit is well-founded. -/
theorem Witness.ambient_collapse_equiv :
    ∃ f : {p : V // AmbientLimitNode X history p} ≃ {x : V // AmbientCollapsed X history x},
      (∀ a, AmbientCollapseAt X history a.val (f a).val) ∧
      ∀ a b, AmbientCompare E X history a.val b.val ↔ (f a).val ∈ (f b).val :=
  Collapse.class_collapse_equiv wellFounded
    (fun _ nodes => w.ambient_local_collapse closed clock pairs onto states wellFounded nodes)

end Collapse
end OpenTuring.Theory.I0.Iteration
