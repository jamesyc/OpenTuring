module
public import OpenTuring.Calculus.Applicative.FirstOrder.Coding
public import OpenTuring.Calculus.Applicative.FirstOrder.CoreModels
public import OpenTuring.FirstOrder.InternalTermEvaluation.Quotes

/-! An internal term evaluator assembled from fixed arithmetic graphs for the
seven applicative operations. The construction proves literal compatibility
with the signature's existing symbol coding. It does not assume congruence,
positivity, or any equation of the applicative theories. -/
@[expose] public section
namespace OpenTuring.Calculus.Applicative.FirstOrder
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open OpenTuring.FirstOrder.InternalTermEvaluation
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

structure OperationGraphs (s : Operations V) where
  testerGraph : 𝚺ᴬ₁.Semisentence 1
  substitutionGraph : 𝚺ᴬ₁.Semisentence 1
  baseGraph : 𝚺ᴬ₁.Semisentence 1
  constantGraph : 𝚺ᴬ₁.Semisentence 2
  headerGraph : 𝚺ᴬ₁.Semisentence 2
  appGraph : 𝚺ᴬ₁.Semisentence 3
  argumentGraph : 𝚺ᴬ₁.Semisentence 3
  tester_defined : 𝚺ᴬ₁-Function₀ s.tester via testerGraph
  substitution_defined : 𝚺ᴬ₁-Function₀ s.substitution via substitutionGraph
  base_defined : 𝚺ᴬ₁-Function₀ s.base via baseGraph
  constant_defined : 𝚺ᴬ₁-Function₁ s.constant via constantGraph
  header_defined : 𝚺ᴬ₁-Function₁ s.header via headerGraph
  app_defined : 𝚺ᴬ₁-Function₂ s.app via appGraph
  argument_defined : 𝚺ᴬ₁-Function₂ s.argument via argumentGraph

namespace OperationGraphs
variable {s : Operations V}

noncomputable def operation (s : Operations V) (arity symbol values : V) : V :=
  if arity = 0 then
    if symbol = 0 then s.tester else if symbol = 1 then s.substitution
      else if symbol = 2 then s.base else 1
  else if arity = 1 then
    if symbol = 0 then s.constant values.[0] else if symbol = 1 then s.header values.[0] else 1
  else if arity = 2 then
    if symbol = 0 then s.app values.[0] values.[1]
      else if symbol = 1 then s.argument values.[0] values.[1] else 1
  else 1

noncomputable def graph (tester substitution base : 𝚺ᴬ₁.Semisentence 1)
    (constant header : 𝚺ᴬ₁.Semisentence 2) (app argument : 𝚺ᴬ₁.Semisentence 3) :
    𝚺ᴬ₁.Semisentence 4 := .mkSigma
  “out arity symbol values. ∃ left right,
    !nthDef left values 0 ∧ !nthDef right values 1 ∧
    ((arity = 0 ∧ ((symbol = 0 ∧ !tester out) ∨
      (symbol = 1 ∧ !substitution out) ∨ (symbol = 2 ∧ !base out) ∨
      (symbol ≠ 0 ∧ symbol ≠ 1 ∧ symbol ≠ 2 ∧ out = 1))) ∨
    (arity = 1 ∧ ((symbol = 0 ∧ !constant out left) ∨
      (symbol = 1 ∧ !header out left) ∨ (symbol ≠ 0 ∧ symbol ≠ 1 ∧ out = 1))) ∨
    (arity = 2 ∧ ((symbol = 0 ∧ !app out left right) ∨
      (symbol = 1 ∧ !argument out left right) ∨ (symbol ≠ 0 ∧ symbol ≠ 1 ∧ out = 1))) ∨
    (arity ≠ 0 ∧ arity ≠ 1 ∧ arity ≠ 2 ∧ out = 1))”

noncomputable def algebra (g : OperationGraphs s) : Algebra V where
  operation := operation s
  graph := graph g.testerGraph g.substitutionGraph g.baseGraph g.constantGraph g.headerGraph
    g.appGraph g.argumentGraph
  defined := by
    let := g.tester_defined
    let := g.substitution_defined
    let := g.base_defined
    let := g.constant_defined
    let := g.header_defined
    let := g.app_defined
    let := g.argument_defined
    refine .mk fun v => ?_
    simp only [graph]
    simp
    unfold operation
    split_ifs <;> simp_all

theorem compatible (g : OperationGraphs s) (R : V → V → Prop) :
    g.algebra.Compatible (structureOf s R) := by
  intro arity symbol values
  cases symbol with
  | tester =>
    change operation s (0 : V) (0 : V) _ = s.tester
    simp [operation]
  | substitution =>
    change operation s (0 : V) ((1 : Nat) : V) _ = s.substitution
    simp [operation]
  | base =>
    change operation s (0 : V) ((2 : Nat) : V) _ = s.base
    simp [operation]
  | constant =>
    change operation s ((1 : Nat) : V) (0 : V) (matrixToVec values) = s.constant (values 0)
    simp [operation]
    rfl
  | header =>
    change operation s ((1 : Nat) : V) ((1 : Nat) : V) (matrixToVec values) = s.header (values 0)
    simp [operation]
    rfl
  | application =>
    change operation s ((2 : Nat) : V) (0 : V) (matrixToVec values) = s.app (values 0) (values 1)
    simp [operation]
    rfl
  | argument =>
    change operation s ((2 : Nat) : V) ((1 : Nat) : V) (matrixToVec values) = s.argument (values 0) (values 1)
    simp [operation]
    rfl

end OperationGraphs
end OpenTuring.Calculus.Applicative.FirstOrder
