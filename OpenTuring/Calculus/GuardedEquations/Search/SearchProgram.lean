module
public import OpenTuring.Calculus.RelationEquations.Guarded.Signature
public import OpenTuring.Compiler.Source
public import OpenTuring.Compiler.SelectorPolicy
public import OpenTuring.Compiler.PrefixTree.WordCompiler
public import OpenTuring.Calculus.GuardedEquations.Search.RegisterLayout
@[expose] public section

open OpenTuring.Encoding.Words

namespace OpenTuring.Equational.SearchProgram

variable {Reg : Type} [DecidableEq Reg] [RegisterLayout Reg]

open OpenTuring.Compiler
open OpenTuring.Compiler.Source (inc dec break_ continue_ halt block decrementIfPositive ifZeroElseDecrement whileDecrementing clear move unpair)
open OpenTuring.Calculus.RelationEquations.Guarded.Templates (Instruction equations equationInstructions)

/-- Copy through the only auxiliary register. The copy finishes with
that register cleared, ready for the next unpair or exchange. -/
def copy (source target : Reg) : (Program Reg) :=
  .seq (whileDecrementing source (.seq (inc target) (inc u))) (move u source)

def pop (source target : Reg) : (Program Reg) :=
  .seq (unpair target u source) (move u source)

def read (target : Reg) : (Program Reg) := .seq (pop pl tok) (move tok target)

def compare : (Program Reg) :=
  .seq (whileDecrementing tok (ifZeroElseDecrement expected (clear gues)))
    (decrementIfPositive expected (.seq (clear expected) (clear gues)))

def eat : (Program Reg) := .seq (pop fr tok) compare

def exchange : (Program Reg) := block [move fr u, move lv fr, move u lv]

def dictionaryPart (takeLeft : Bool) : (Program Reg) :=
  let selected := if takeLeft then expected else u
  let discarded := if takeLeft then u else expected
  block [unpair expected u tmp, move selected tmp, clear discarded]

def dictionarySlot (slot : Fin 4) : List (Program Reg) :=
  List.replicate slot.val (dictionaryPart true) ++
    if slot.val < 3 then [dictionaryPart false] else []

def scanBody (slot : Fin 4) : (Program Reg) :=
  block ([pop tmp expected, copy expected goal, inc expected, eat, pop tmp expected] ++
    List.replicate (if slot.val = 3 then 3 else 0) (inc expected) ++ [eat])

def scan (slot : Fin 4) : (Program Reg) :=
  block ([clear goal, clear tmp, copy dc tmp] ++ dictionarySlot slot ++
    [inc goal, whileDecrementing goal (scanBody slot)])

def literalToken (token : Token) : (Program Reg) :=
  block (List.replicate (token.arity+1) (inc expected) ++ [eat] ++
    List.replicate token.tag (inc expected) ++ [eat])

def instruction : Instruction → (Program Reg)
  | .literal token => literalToken token
  | .capture slot => scan slot
  | .reverse => exchange

def dispatchBy (counter : Reg) : List (Program Reg) → (Program Reg)
  | [] => break_ 0
  | [p] => p
  | p :: q :: rest =>
    .seq (.seq (dec counter) (.seq (dispatchBy counter (q :: rest)) (break_ 1))) p

abbrev dispatch := dispatchBy goal

/-- The right-identity and associativity split uses slot a's dictionary suffix. -/
def selectorPolicy : OpenTuring.Compiler.Source.SelectorPolicy (Option Instruction) :=
  OpenTuring.Compiler.Source.SelectorPolicy.forPair (some (.literal ⟨0, 5⟩)) (some (.literal ⟨2, 4⟩))

def suffixFork (keys : List (Option Instruction)) : Bool :=
  match selectorPolicy.source keys with
  | .stream => false
  | .dictionarySuffix => true

theorem suffixFork_length (keys : List (Option Instruction)) (uses : suffixFork keys = true) :
    keys.length = 2 := by
  apply selectorPolicy.suffix_binary
  cases h : selectorPolicy.source keys
  · simp [suffixFork, h] at uses
  · rfl

def choose (keys : List (Option Instruction)) (branches : Option Instruction → List (Program Reg)) :
    List (Program Reg) :=
  match keys with
  | [] => []
  | [key] => branches key
  | first :: second :: rest =>
    if suffixFork keys then
      [dispatchBy tmp [block (branches first), block (branches second)]]
    else [read goal, dispatch ((first :: second :: rest).map fun key => block (branches key))]

/-- Bounded compilation exposes its depth requirement instead of silently
truncating a word. The underlying implementation is shared by arbitrary key and
instruction types. -/
def trie (fuel : Nat) (words : List (List Instruction))
    (enough : ∀ word ∈ words, word.length < fuel) : List (Program Reg) :=
  Source.PrefixTree.compileWordsWithin instruction choose fuel words enough

def rows : List (Program Reg) :=
  Source.PrefixTree.compileWords instruction choose (equations.map equationInstructions)

def restart : (Program Reg) := block ([copy np pl, inc np, clear fr] ++ List.replicate 4 (inc fr))

def produce : (Program Reg) :=
  block [pop pl tok, whileDecrementing tok (.seq (inc gues) (inc lv))]

def contextField : (Program Reg) := .seq (pop lv expected) eat

/-- Zero ends the context section without swapping. A positive code
spends pairs of units on context tokens, and the final odd unit exchanges
the two sides. -/
def contextScan : (Program Reg) :=
  .seq (dec goal) (.seq
    (.seq (dec goal) (.seq (.seq contextField contextField) (continue_ 2)))
    exchange)

def output : List (Program Reg) :=
  [clear goal, move fr expected, move lv tok, compare, clear dc]

def accept : (Program Reg) :=
  decrementIfPositive gues (block [ifZeroElseDecrement gues halt, inc fr, inc fr, move gues fr])

def main : (Program Reg) :=
  block ([ifZeroElseDecrement pl restart, produce, read goal, contextScan, read dc] ++ rows ++ output ++ [accept])

end OpenTuring.Equational.SearchProgram
