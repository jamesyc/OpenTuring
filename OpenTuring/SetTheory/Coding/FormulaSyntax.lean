module
public import Foundation.FirstOrder.SetTheory.Recursion.Seq
public import OpenTuring.SetTheory.Graphs.FoundationSyntax

/-! First-order formulas for satisfaction of a set-coded formula word.
Words are finite sequences of expression nodes, each recording its arity,
connective tag and operand references. Binders append to the parameter tuple.
The evaluation table records a set of satisfying tuples at each node. -/
@[expose] public section

namespace OpenTuring.SetTheory.Coding.FormulaWords

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Graphs

def finiteOrdinalDef : Nat → SetTheorySemisentence 1
  | 0 => isEmpty
  | n + 1 => “x. ∃ p, !(finiteOrdinalDef n) p ∧ !succ.dfn x p”

def arityDef : SetTheorySemisentence 3 :=
  f“result word index. result = !kpair.π₁.dfn (!znth.dfn word index)”

def kindDef : SetTheorySemisentence 3 :=
  f“result word index. result = !kpair.π₁.dfn (!kpair.π₂.dfn (!znth.dfn word index))”

def firstDef : SetTheorySemisentence 3 :=
  f“result word index. result = !kpair.π₁.dfn (!kpair.π₂.dfn (!kpair.π₂.dfn (!znth.dfn word index)))”

def secondDef : SetTheorySemisentence 3 :=
  f“result word index. result = !kpair.π₂.dfn (!kpair.π₂.dfn (!kpair.π₂.dfn (!znth.dfn word index)))”

def formulaNodeDef : SetTheorySemisentence 2 :=
  “word index. ∃ n kind x y w,
     !arityDef n word index ∧ !kindDef kind word index ∧ !firstDef x word index ∧ !secondDef y word index ∧
     !isω w ∧ n ∈ w ∧
     ((!(finiteOrdinalDef 0) kind ∧ x ∈ n ∧ y ∈ n) ∨
      (!(finiteOrdinalDef 1) kind ∧ x ∈ n ∧ y ∈ n) ∨
      !(finiteOrdinalDef 2) kind ∨
      (!(finiteOrdinalDef 3) kind ∧ x ∈ index ∧ y ∈ index ∧ !arityDef n word x ∧ !arityDef n word y) ∨
      (!(finiteOrdinalDef 4) kind ∧ x ∈ index ∧ (∃ a, !succ.dfn a n ∧ !arityDef a word x)) ∨
      (!(finiteOrdinalDef 5) kind ∧ x ∈ index ∧ y ∈ n ∧ ∃ a, !succ.dfn a n ∧ !arityDef a word x))”

def formulaWordDef : SetTheorySemisentence 1 :=
  “word. !seq.dfn word ∧ ∃ n w, !lh.dfn n word ∧ !isω w ∧ n ∈ w ∧ ∀ i ∈ n, !formulaNodeDef word i”

def tupleDef : SetTheorySemisentence 3 :=
  f“d args arity. !seq.dfn args ∧ !lh.dfn arity args ∧ !range.dfn args ⊆ d”

def tupleUniverseDef : SetTheorySemisentence 2 :=
  “d args. ∃ n w, !isω w ∧ n ∈ w ∧ !tupleDef d args n”

def nodeSatisfactionDef : SetTheorySemisentence 5 :=
  f“d word index table args.
    ∃ tag x y, !kindDef tag word index ∧ !firstDef x word index ∧ !secondDef y word index ∧
      ((!(finiteOrdinalDef 0) tag ∧ !znth.dfn args x ∈ !znth.dfn args y) ∨
       (!(finiteOrdinalDef 1) tag ∧ !znth.dfn args x = !znth.dfn args y) ∨
       (!(finiteOrdinalDef 3) tag ∧ (args ∈ !znth.dfn table x → args ∈ !znth.dfn table y)) ∨
       (!(finiteOrdinalDef 4) tag ∧ (∃ value ∈ d, !seqCons.dfn args value ∈ !znth.dfn table x)) ∨
       (!(finiteOrdinalDef 5) tag ∧ ∃ value ∈ d, value ∈ !znth.dfn args y ∧
          !seqCons.dfn args value ∈ !znth.dfn table x))”

def evaluationPrefixDef : SetTheorySemisentence 4 :=
  “d word count table. !seq.dfn table ∧ !lh.dfn count table ∧
    ∀ index ∈ count, ∀ args, ∃ values, !znth.dfn values table index ∧
     (args ∈ values ↔ !tupleUniverseDef d args ∧
       (∃ n, !lh.dfn n args ∧ !arityDef n word index) ∧ !nodeSatisfactionDef d word index table args)”

def satisfiesDef : SetTheorySemisentence 4 :=
  “d word index args. ∃ length table values, !lh.dfn length word ∧
    !evaluationPrefixDef d word length table ∧ !znth.dfn values table index ∧ args ∈ values”

def readsTupleDef : SetTheorySemisentence 3 :=
  “g labels values. !seq.dfn values ∧ ∃ n,
    !lh.dfn n labels ∧ !lh.dfn n values ∧
    ∀ i ∈ n, ∃ label value, !znth.dfn label labels i ∧ !znth.dfn value values i ∧ !atDef g label value”

def preservesSatisfactionDef : SetTheorySemisentence 3 :=
  “D target j. ∀ word, !formulaWordDef word →
    ∀ length, !lh.dfn length word → ∀ index ∈ length,
      ∀ arity, !arityDef arity word index → ∀ args, !tupleDef D args arity →
        ∀ images, !readsTupleDef j args images →
          (!satisfiesDef D word index args ↔ !satisfiesDef target word index images)”

end OpenTuring.SetTheory.Coding.FormulaWords
