module
public import OpenTuring.SetTheory.Classes.Coded.TupleSemantics
public import OpenTuring.Theory.I0.Axiom
public import OpenTuring.SetTheory.Coding.CodedElementarity
public import OpenTuring.SetTheory.Rank.FoundationCollection
public import OpenTuring.SetTheory.Coding.FoundationOperations
public import OpenTuring.SetTheory.Classes.RelativeConstructibleSemantics

public section

open OpenTuring.SetTheory.Classes (RelativeConstructible relativeConstructible_defines)

open OpenTuring.SetTheory.Coding.FormulaWords

open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Graphs

open OpenTuring.SetTheory.Classes (ConstructiblePoint basePoint)

namespace OpenTuring.Theory.I0.Iteration

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Coding.AssignmentCode (At)
open OpenTuring.SetTheory.Coding.SetAssignments (At_definable at_iff_mem_kpair)

open OpenTuring.Theory.I0 (constructibleFunctionDef)
open OpenTuring.SetTheory.Graphs (functionGraph_defines)
open OpenTuring.SetTheory.RelativeHierarchy
open OpenTuring.SetTheory.Graphs (functionGraphOver functionGraphOver_apply functionGraphOver_function)

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

local notation "E" => (fun (x y : V) => x ∈ y)

/-- A constructible graph with the exact domain of the I₀ ultrapower. -/
structure Representative (X : V) where
  graph : ConstructiblePoint X
  total : graph.val ∈ range graph.val ^ X

theorem Representative.ext_graph {X : V} {f g : Representative X} (same : f.graph.val = g.graph.val) : f = g := by
  have graph : f.graph = g.graph := Subtype.ext same
  cases f
  cases g
  cases graph
  rfl

theorem graph_value_in_class {X : V} (graph : ConstructiblePoint X) {x y : V} (assigned : At E graph.val x y) :
    RelativeConstructible X y :=
  (graph_components_in_class graph.property ((at_iff_mem_kpair graph.val x y).mp assigned)).2

theorem representative_eval (X f : V) : constructibleFunctionDef.Evalb ![X, f] ↔
    ∃ g : Representative X, g.graph.val = f := by
  have read : constructibleFunctionDef.Evalb ![X, f] ↔
      RelativeConstructible X f ∧ f ∈ range f ^ X ∧ ∀ y ∈ range f, RelativeConstructible X y := by
    simp [constructibleFunctionDef, relativeConstructible_defines.iff, OpenTuring.SetTheory.Graphs.functionGraph_defines.iff, range.defined.iff,
      Matrix.comp_vecCons', Function.comp_def, Matrix.vec_single_eq_const]
  rw [read]
  constructor
  · rintro ⟨known, function, _⟩
    exact ⟨⟨⟨f, known⟩, function⟩, rfl⟩
  · rintro ⟨g, rfl⟩
    refine ⟨g.graph.property, g.total, fun y hy => ?_⟩
    obtain ⟨x, edge⟩ := mem_range_iff.mp hy
    exact graph_value_in_class g.graph ((at_iff_mem_kpair _ _ _).mpr edge)

variable {X : V}

private theorem Representative.at_existsUnique (g : Representative X) (t : ConstructiblePoint X)
    (inside : t.val ∈ X) : ∃! u : ConstructiblePoint X, At E g.graph.val t.val u.val := by
  obtain ⟨y, pair, unique⟩ := exists_unique_of_mem_function g.total t.val inside
  have assigned := (at_iff_mem_kpair g.graph.val t.val y).mpr pair
  refine ⟨⟨y, graph_value_in_class g.graph assigned⟩, assigned, fun u edge => ?_⟩
  exact Subtype.ext (unique u.val ((at_iff_mem_kpair _ _ _).mp edge))

/-- Read a constructible function, using the carrier itself as the
default outside the function's domain. -/
noncomputable def Representative.value (g : Representative X) (t : ConstructiblePoint X) : ConstructiblePoint X := by
  classical
  exact if h : t.val ∈ X then Classical.choose! (g.at_existsUnique t h) else basePoint X

theorem Representative.value_at (g : Representative X) (t u : ConstructiblePoint X) (inside : t.val ∈ X) :
    u = g.value t ↔ At E g.graph.val t.val u.val := by
  rw [Representative.value, dite_eq_left inside]
  exact Classical.choose!_eq_iff_right (g.at_existsUnique t inside)

theorem Representative.value_defined (g : Representative X) [(ConstructiblePoint X)↓[ℒₛₑₜ] ⊧* 𝗭𝗙] :
    ℒₛₑₜ-function₁ g.value := by
  let carrier := basePoint X
  let relation (u t : ConstructiblePoint X) :=
    (t ∈ carrier ∧ At (fun a b : ConstructiblePoint X => a ∈ b) g.graph t u) ∨ (t ∉ carrier ∧ u = carrier)
  have defined : ℒₛₑₜ-relation relation := by
    have atGraph := At_definable (V := ConstructiblePoint X)
    unfold relation
    definability
  apply defined.of_iff
  intro v
  by_cases present : (v 1).val ∈ X
  · have inside : v 1 ∈ carrier := present
    simpa [relation, inside, class_at_iff] using
      g.value_at (v 1) (v 0) present
  · have outside : v 1 ∉ carrier := present
    simp [Representative.value, present, relation, outside, carrier]

section DefinableGraphs

variable [(ConstructiblePoint X)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

local notation "Point" => ConstructiblePoint X

theorem Representative.class_function (f : Representative X) : f.graph ∈ range f.graph ^ basePoint X :=
  (class_function_iff f.graph (basePoint X) (range f.graph)).mpr ((class_range_val f.graph).symm ▸ f.total)

/-- Replacement forms an admissible graph from a definable selection on
the carrier. This takes place inside the constructible class. -/
noncomputable def Representative.ofDefinable (F : Point → Point) (defined : ℒₛₑₜ-function₁ F) : Representative X := by
  let g := functionGraphOver (basePoint X) F defined
  have function : g ∈ range g ^ basePoint X := functionGraphOver_function _ _ F defined fun t inside =>
    mem_range_of_kpair_mem ((functionGraphOver_apply (basePoint X) F defined t (F t)).mpr ⟨inside, rfl⟩)
  exact ⟨g, mem_function_range_of_mem_function ((class_function_iff g (basePoint X) (range g)).mp function)⟩

theorem Representative.ofDefinable_value (F : Point → Point) (defined : ℒₛₑₜ-function₁ F)
    (t : Point) (inside : t.val ∈ X) : (Representative.ofDefinable F defined).value t = F t := by
  let g := Representative.ofDefinable F defined
  have entry : (⟨t, F t⟩ₖ : Point) ∈ g.graph :=
    (functionGraphOver_apply (basePoint X) F defined t (F t)).mpr ⟨inside, rfl⟩
  have evaluated := (class_at_iff g.graph t (F t)).mp ((at_iff_mem_kpair _ _ _).mpr entry)
  exact ((g.value_at t (F t) inside).mpr evaluated).symm

noncomputable def Representative.constant (x : Point) : Representative X :=
  Representative.ofDefinable (fun _ => x) (by definability)

theorem Representative.constant_value (x t : ConstructiblePoint X) (inside : t.val ∈ X) :
    (Representative.constant x).value t = x := by
  exact Representative.ofDefinable_value _ _ t inside

end DefinableGraphs

end OpenTuring.Theory.I0.Iteration
