module
public import I3_276.Proof.Enumeration
public import I3_276.Search.Program
@[expose] public section

open OpenTuring

open OpenTuring.Rewriting
open OpenTuring.Encoding.Words

namespace I3_276.Enumeration

open OpenTuring.Calculus.RelationEquations.Guarded.Templates
open PackedCaptures (fields)

def Choice.equation : Choice → Equation
  | .converse => converse_nand
  | .identity => right_identity
  | .assoc => product_assoc
  | .stage => stage_equation
  | .bundle => guarded_bundle
  | .domain => OpenTuring.Calculus.RelationEquations.Guarded.Templates.domain
  | .closure => domain_closure
  | .boolR => boolean_right
  | .boolL => boolean_left
  | .seed => membership_seed

def Choice.dropCount : Choice → Nat
  | .converse => 1
  | .assoc => 2
  | _ => 0

def Choice.sides (c : Choice) : List Instruction × List Instruction :=
  let e := c.equation
  let lhs := (Calculus.pattern e.1).instructions
  let rhs := (Calculus.pattern e.2).instructions
  (lhs.take (lhs.length - c.dropCount), rhs.take (rhs.length - c.dropCount))

def order : List Choice :=
  [.converse, .identity, .assoc, .stage, .bundle, .domain, .closure, .boolR, .boolL, .seed]

theorem matches_program : (order.map fun c => c.sides.1 ++ [.reverse] ++ c.sides.2) = Search.words := rfl

/-- No token side crosses an internal side-exchange instruction. -/
theorem one_exchange (c : Choice) : .reverse ∉ c.sides.1 ∧ .reverse ∉ c.sides.2 := by
  cases c <;> decide +kernel

/-- Substituting the concrete packed captures into every emitted line of the
source produces exactly the token pair used by the numerical trial relation. -/
theorem source_side_tokens (c : Choice) (w : Nat) :
    (c.sides.1.flatMap (OpenTuring.Rewriting.PatternInstruction.substitute (fields w)),
      c.sides.2.flatMap (OpenTuring.Rewriting.PatternInstruction.substitute (fields w))) = TokenTrial.words c.branch w := by
  cases c <;> simp only [Choice.sides,Choice.equation,Choice.dropCount,Choice.branch,TokenTrial.words,
    Nat.sub_zero,List.take_length, ←OpenTuring.Rewriting.GuardedPattern.instantiate_instructions]
  all_goals rfl

/-- A projection of the source trie retaining its selector operations and
the identity of the emitted word. Single-key nodes consume no selector. -/
abbrev Line := List Instruction × Choice

open OpenTuring.Compiler.Source (PrefixTree)

def labelTrie (fuel : Nat) (entries : List Line) : SelectorTree :=
  Search.selectorPolicy.project (PrefixTree.build fuel entries)

def selectorTree : SelectorTree :=
  let entries := Search.words.zip order
  labelTrie (PrefixTree.sufficientFuel entries) entries

/-- The source words and their row labels are retained at the exact terminal paths. -/
theorem selectorWords_lookup (word : List Instruction) :
    let entries := Search.words.zip order
    (PrefixTree.build (PrefixTree.sufficientFuel entries) entries).lookup word =
      PrefixTree.labelsAt entries word :=
  PrefixTree.lookup_build_sufficient _ word

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem concrete_selector_tree : selectorTree = referenceTree := by rfl

/-- For every stream and dictionary, the selector tree of the real source
chooses exactly the scheduler's row and leaves exactly its claimed suffix. -/
theorem selectorTree_run (dict codes : Nat) :
    selectorTree.run OpenTuring.Encoding.Pairing.Cantor.unpair
      (fun value index => decide (value = index)) (fun () => TokenTrial.afterA dict) selectorDepth codes =
        .ok (choose dict codes) := by
  rw [concrete_selector_tree]
  exact referenceTree_run _ _ _ _

end I3_276.Enumeration
