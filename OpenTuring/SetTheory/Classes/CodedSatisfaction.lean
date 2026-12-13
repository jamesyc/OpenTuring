module
public import OpenTuring.Logic.Membership.UncheckedSetFormula

open OpenTuring.Logic.Membership

/-! Formula codes and truth sets for the internal syntax of membership structures. -/

@[expose] public section

namespace OpenTuring.Logic.Membership.UncheckedSetFormula


/-- A postorder syntax row is a tagged pair of operands. The five tags
denote equality, membership, negation, conjunction and existential binding. -/
def syntaxRow (rows i : Nat) (body : Nat → Nat → Nat → UncheckedSetFormula) : UncheckedSetFormula :=
  someSet fun row => someSet fun tag => someSet fun operands =>
    someSet fun first => someSet fun second =>
      allOf [graphValue rows i row, orderedPair tag operands row,
        orderedPair first second operands, body tag first second]

def validRow (arity i tag first second : Nat) : UncheckedSetFormula :=
  anyOf [
    allOf [numeral 0 tag, mem first arity, mem second arity],
    allOf [numeral 1 tag, mem first arity, mem second arity],
    both (numeral 2 tag) (mem first i),
    allOf [numeral 3 tag, mem first i, mem second i],
    allOf [numeral 4 tag, mem first arity, mem second i]
  ]

def syntaxCode (w arity count rows : Nat) : UncheckedSetFormula :=
  allOf [mem arity w, mem count w, neg (empty count), functionOn rows count,
    eachIn count fun i => syntaxRow rows i fun tag first second =>
      allOf [mem first w, mem second w, validRow arity i tag first second]]

def agreesAway (arity old new index : Nat) : UncheckedSetFormula :=
  eachIn arity fun i => implies (neg (eq i index))
    (every fun x => iff (graphValue old i x) (graphValue new i x))

def atomicTruth (relation : Nat → Nat → UncheckedSetFormula) (env first second : Nat) : UncheckedSetFormula :=
  someSet fun x => someSet fun y =>
    allOf [graphValue env first x, graphValue env second y, relation x y]

def rowTruth (arity stage sat env tag first second : Nat) : UncheckedSetFormula :=
  anyOf [
    both (numeral 0 tag) (atomicTruth eq env first second),
    both (numeral 1 tag) (atomicTruth mem env first second),
    both (numeral 2 tag) (neg (graphValue sat first env)),
    allOf [numeral 3 tag, graphValue sat first env, graphValue sat second env],
    both (numeral 4 tag)
      (someSet fun amended =>
        allOf [functionInto amended arity stage, agreesAway arity env amended first,
          graphValue sat second amended])
  ]

/-- A truth set contains the pairs (syntax node, assignment) at which
the finite formula is true. The recursion ranges over the model's own
natural numbers and function graphs. -/
def truthSet (arity count rows stage sat : Nat) : UncheckedSetFormula :=
  eachIn count fun i => every fun env => implies (functionInto env arity stage)
    (syntaxRow rows i fun tag first second =>
      iff (graphValue sat i env) (rowTruth arity stage sat env tag first second))

def mappedAssignment (arity embedding source target : Nat) : UncheckedSetFormula :=
  eachIn arity fun i => every fun x => every fun y =>
    implies (both (graphValue source i x) (graphValue embedding x y)) (graphValue target i y)

def internallyElementaryOn (w stage embedding : Nat) : UncheckedSetFormula :=
  every fun arity => every fun count => every fun rows =>
    implies (syntaxCode w arity count rows)
      (someSet fun sat =>
        both (truthSet arity count rows stage sat)
          (eachIn count fun i => every fun source => every fun target =>
            implies (allOf [functionInto source arity stage, functionInto target arity stage,
                mappedAssignment arity embedding source target])
              (iff (graphValue sat i source) (graphValue sat i target))))

end OpenTuring.Logic.Membership.UncheckedSetFormula
