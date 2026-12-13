module

public import OpenTuring.Compiler.SelectorTree

/-! The selector branching order and the paths tested by the physical decoder. -/

@[expose] public section

namespace I3_276.Enumeration

open OpenTuring.Compiler.Source

inductive Choice where
  | converse | identity | assoc | stage | bundle | domain | closure | boolR | boolL | seed
  deriving DecidableEq, Inhabited

abbrev SelectorTree := OpenTuring.Compiler.Source.SelectorTree Choice

/-- The dictionary fork after stream indices [1, 0] branches without popping
another selector. Every last arm accepts all remaining indices. -/
def referenceTree : SelectorTree := .arms false
  [.leaf .converse, .arms false [.arms true [.leaf .identity, .leaf .assoc], .leaf .stage],
   .arms false [.leaf .bundle, .arms false [.leaf .domain, .leaf .closure], .leaf .boolR],
   .leaf .boolL, .leaf .seed]

def selectorDepth : Nat := 4

/-- The checked reference has a branch at every selector index. -/
def selectReference {W : Type} (read : W → W × W) (atIndex : W → Nat → Bool)
    (afterA : Unit → W) (word : W) : Choice × W :=
  (referenceTree.run read atIndex afterA selectorDepth word).toOption.getD (.seed,word)

theorem referenceTree_run {W : Type} (read : W → W × W) (atIndex : W → Nat → Bool)
    (afterA : Unit → W) (word : W) :
    referenceTree.run read atIndex afterA selectorDepth word =
      .ok (selectReference read atIndex afterA word) := by
  obtain ⟨result, ran⟩ := SelectorTree.run_success read atIndex afterA (word := word)
    (show referenceTree.valid selectorDepth = true from rfl)
  unfold selectReference
  rw [ran]
  rfl

/-- A physical selector test counts positive branches and tests for zero
unless the branch is the saturated final arm. -/
inductive RouteStep where
  | stream (index : Nat) (last : Bool)
  | dictionary (nonzero : Bool)

/-- Paths checked against the physical decoder. The dictionary branch is
included here but omitted from the numerical prefix. -/
def Choice.route : Choice → List RouteStep
  | .converse => [.stream 0 false]
  | .identity => [.stream 1 false, .stream 0 false, .dictionary false]
  | .assoc => [.stream 1 false, .stream 0 false, .dictionary true]
  | .stage => [.stream 1 false, .stream 1 true]
  | .bundle => [.stream 2 false, .stream 0 false]
  | .domain => [.stream 2 false, .stream 1 false, .stream 0 false]
  | .closure => [.stream 2 false, .stream 1 false, .stream 1 true]
  | .boolR => [.stream 2 false, .stream 2 true]
  | .boolL => [.stream 3 false]
  | .seed => [.stream 4 true]

def RouteStep.digit : RouteStep → Option Nat
  | .stream index _ => some index
  | .dictionary _ => none

def Choice.prefixPath (choice : Choice) : List Nat :=
  choice.route.filterMap RouteStep.digit

def RouteStep.directions : RouteStep → List Bool
  | .stream index last => List.replicate index true ++ if last then [] else [false]
  | .dictionary nonzero => [nonzero]

end I3_276.Enumeration
