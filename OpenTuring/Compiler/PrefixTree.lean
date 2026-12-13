module

public import Init.Data.List.Basic

/-! Ordered prefix trees of labelled words. -/

@[expose] public section

namespace OpenTuring.Compiler.Source

/-- Exhaustion is separate from a complete prefix. Labels ending at a prefix
are retained even when other words have outgoing edges. -/
inductive PrefixTree (Key : Type u) (Label : Type v) where
  | exhausted
  | leaf (labels : List Label)
  | fork (labels : List Label) (arms : List (Key × PrefixTree Key Label))

namespace PrefixTree

/-- Heads in their first occurrence order. -/
def headKeys {Key : Type u} {Label : Type v} [BEq Key]
    (words : List (List Key × Label)) : List Key :=
  (words.filterMap fun word => word.1.head?).eraseDups

/-- All tails for a head, in the input order. -/
def tails {Key : Type u} {Label : Type v} [BEq Key]
    (key : Key) (words : List (List Key × Label)) : List (List Key × Label) :=
  (words.filter fun word => word.1.head? == some key).map fun (tokens, label) => (tokens.tail, label)

/-- Group nonempty words by the first occurrence of each head. -/
def groups {Key : Type u} {Label : Type v} [BEq Key]
    (words : List (List Key × Label)) : List (Key × List (List Key × Label)) :=
  (headKeys words).map fun key => (key, tails key words)

/-- Reading a node consumes one unit of fuel, even when its words have
all ended. -/
def build {Key : Type u} {Label : Type v} [BEq Key] :
    Nat → List (List Key × Label) → PrefixTree Key Label
  | 0, _ => .exhausted
  | fuel + 1, words =>
    let labels := words.filterMap fun (tokens, label) =>
      if tokens.isEmpty then some label else none
    match groups words with
    | [] => .leaf labels
    | arms => .fork labels (arms.map fun (key, tails) => (key, build fuel tails))

mutual
  /-- Interpret exhaustion, terminal labels, and ordered forks separately. -/
  def fold {Key : Type u} {Label : Type v} {Result : Type (max u w)}
      (exhausted : Result) (leaf : List Label → Result)
      (fork : List Label → List (Key × Result) → Result) : PrefixTree Key Label → Result
    | .exhausted => exhausted
    | .leaf labels => leaf labels
    | .fork labels arms => fork labels (foldArms exhausted leaf fork arms)
  termination_by structural tree => tree

  def foldArms {Key : Type u} {Label : Type v} {Result : Type (max u w)}
      (exhausted : Result) (leaf : List Label → Result)
      (fork : List Label → List (Key × Result) → Result) : List (Key × PrefixTree Key Label) → List (Key × Result)
    | [] => []
    | (key, child) :: rest => (key, fold exhausted leaf fork child) :: foldArms exhausted leaf fork rest
  termination_by structural arms => arms
end

end PrefixTree
end OpenTuring.Compiler.Source
