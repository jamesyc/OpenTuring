module

public import OpenTuring.Theory.NFU.GraphCollections
public import OpenTuring.Theory.NFU.GraphTransposition
public import OpenTuring.Theory.NFU.CantorianRaising

/-! Full CS fixes every represented, stable, transitive collection of graph
types. The type-raising function is first represented by the generic finite
singleton-cycle construction. Internal well-foundedness is then applied to
the actual represented collection of nonfixed points.
-/
@[expose] public section
namespace OpenTuring.Theory.NFU.SetModel
open OpenTuring.SetTheory.Arithmetic
open OpenTuring.SetTheory.Membership
open NF (Definable)
variable {V : Type u} {S : V → Prop} {E : V → V → Prop} [Nonempty V]
variable (model : SetModel S E)

theorem graphRaise_restricted_defined (cs : OpenTuring.SetTheory.Cantorian.Axiom E)
    {source : V} (contained : ∀ x, E x source → model.IsGraphType x)
    (stable : model.GraphStable source) :
    Definable E (fun _ : Fin 2 => 0)
      (fun args => E (args 0) source ∧ model.graphRaise (args 0) = args 1) :=
  model.periodic_function_defined cs
    (fun x hx y => model.graphType_not_singleton (contained x hx) y) 6 (by decide)
    (model.graphRaise_defined 0 1 rfl)
    (fun x hx => model.graphStable_image stable hx)
    (fun x y hx hy same => model.graphRaise_injective (contained x hx) (contained y hy) same)
    (fun y hy => model.graphStable_preimage stable hy)

theorem graph_stable_fixed (cs : OpenTuring.SetTheory.Cantorian.Axiom E)
    {source : V} (contained : ∀ x, E x source → model.IsGraphType x)
    (stable : model.GraphStable source) (transitive : model.GraphTransitive source) :
    ∀ x, E x source → model.GraphFixed x := by
  classical
  have function := model.graphRaise_restricted_defined cs contained stable
  have fixedDefined : Definable E (fun _ : Fin 1 => 0)
      (fun args => E (args 0) source ∧ model.graphRaise (args 0) = args 0) := by
    have h := function.rename (fun _ : Fin 1 => 0) (fun _ => 0) (fun _ => rfl)
    exact h.congr (fun _ => Iff.rfl)
  have badDefined : Definable E (fun _ : Fin 1 => 0)
      (fun args => E (args 0) source ∧ model.graphRaise (args 0) ≠ args 0) := by
    apply ((Definable.mem_parameter 0 source).and fixedDefined.not).congr
    intro args
    exact ⟨fun h => ⟨h.1, fun same => h.2 ⟨h.1, same⟩⟩,
      fun h => ⟨h.1, fun fixed => h.2 fixed.2⟩⟩
  obtain ⟨bad, _, badSpec⟩ := model.set_exists
    (P := fun x => E x source ∧ model.graphRaise x ≠ x) badDefined
  intro x hx
  refine ⟨contained x hx, ?_⟩
  apply Classical.byContradiction
  intro nonfixed
  obtain ⟨minimal, member, least⟩ := model.graphMembership_wellFounded bad
    ⟨x, (badSpec x).mpr ⟨hx, nonfixed⟩⟩
  obtain ⟨inside, moved⟩ := (badSpec minimal).mp member
  have predecessors : ∀ y, model.GraphMembership y minimal → model.graphRaise y = y := by
    intro y edge
    apply Classical.byContradiction
    intro different
    exact least y ((badSpec y).mpr ⟨transitive minimal inside y edge, different⟩) edge
  apply moved
  apply model.graphMembership_extensional (model.graphRaise_isGraphType minimal) (contained minimal inside)
  intro y
  rw [model.graphRaise_members]
  constructor
  · rintro ⟨z, edge, same⟩
    exact ((predecessors z edge).symm.trans same) ▸ edge
  · intro edge
    exact ⟨y, edge, predecessors y edge⟩

end OpenTuring.Theory.NFU.SetModel
