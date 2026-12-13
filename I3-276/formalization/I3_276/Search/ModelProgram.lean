module
public import I3_276.Search.RowPaths
public import OpenTuring.Calculus.GuardedEquations.Search.Model.TrialExit
@[expose] public section

open OpenTuring
namespace I3_276.ModelSearch
open OpenTuring.Compiler
open OpenTuring.Equational.SearchProgram
open OpenTuring.Calculus.RelationEquations.Guarded.Templates (Instruction)
open I3_276.Search.RowPaths (Tree tree Event)

def prepare (i : Fin 4) : List (Program (Fin 12)) :=
  if i = 2 then [] else
    ([Source.clear goal,Source.clear tmp,copy dc tmp] ++
      (if i = 0 then [dictionaryPart false] else if i = 1 then [dictionaryPart true,dictionaryPart false] else []))

/-- Reify each post-test scan by one mandatory scan body followed by the
reference scanner's pre-test loop. -/
def scan (i : Fin 4) : (Program (Fin 12)) := Source.block (prepare i ++
  [scanBody i,Source.whileDecrementing goal (scanBody i)])

def instruction : Instruction → (Program (Fin 12))
  | .capture i => scan i
  | .reverse => exchange
  | .literal t => literalToken t

def branch (r : (Fin 12)) (p q : (Program (Fin 12))) : (Program (Fin 12)) :=
  .seq (.seq (Source.dec r) (.seq p (Source.break_ 1))) q

def code : Tree → (Program (Fin 12))
  | .done => Source.break_ 0
  | .token i t => .seq (instruction i) (code t)
  | .read t => .seq (read goal) (code t)
  | .test b x y => branch (if b then tmp else goal) (code x) (code y)

def main : (Program (Fin 12)) :=
  Source.block ([Source.ifZeroElseDecrement pl restart,produce,read goal,contextScan,read dc] ++
    [code tree] ++ output ++ [accept])

end I3_276.ModelSearch
