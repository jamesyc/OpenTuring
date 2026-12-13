module
public import I3_276.Calculus.Relabel
public import I3_276.Search.Registers
public import OpenTuring.Compiler.SelectorPolicy
@[expose] public section

namespace I3_276.Search

open OpenTuring.Calculus.RelationEquations.Guarded.Templates
open I3_276.Calculus (pattern)

/-- Continuation labels in the outer scheduler. -/
inductive Label | entry | context | rows deriving Repr, DecidableEq

/-- Register program syntax. A branch first tests and, on the positive
branch, decrements the selected register. The post-test loop executes its
body once before performing this test. -/
inductive Stmt
  | inc (r : Nat)
  | seq (parts : List Stmt)
  | branch (r : Nat) (positive zero : Stmt)
  | loop (r : Nat) (postTest : Bool) (body : Stmt)
  | go (dst : Label)
  | halt
  deriving Inhabited

open Stmt

abbrev np := 0
abbrev pl := 1
abbrev goal := 2
abbrev fr := 3
abbrev guess := 4
abbrev lv := 5
abbrev dc := 6
abbrev u := 7
abbrev tmp := 8
abbrev tok := 9
abbrev expct := 10

def clear (r : Nat) := loop r false (seq [])
def move (r s : Nat) := loop r false (seq [inc s])
def unpair (a b src : Nat) := loop src false (seq [inc b, branch a (seq []) (move b a)])
def copy (src dst : Nat) := seq [loop src false (seq [inc dst, inc u]), move u src]
def pop (src dst : Nat) := seq [unpair dst u src, move u src]
def read (dst : Nat) := seq [pop pl tok, move tok dst]
def compareFields := seq [loop tok false (seq [branch expct (seq []) (clear guess)]),
  branch expct (seq [clear expct, clear guess]) (seq [])]
def eat := seq [pop fr tok, compareFields]
def exchange := seq [move fr u, move lv fr, move u lv]

def dictionaryPart (left : Bool) := seq [unpair expct u tmp,
  move (if left then expct else u) tmp, clear (if left then u else expct)]

def restartFragment := Stmt.seq ([copy np pl, .inc np, clear fr] ++ List.replicate 4 (.inc fr))
def produceFragment := Stmt.seq [pop pl tok,.loop tok false (.seq [.inc guess,.inc lv])]
def fieldFragment := Stmt.seq [pop lv expct,eat]

def outputFragment := Stmt.seq [clear goal, move fr expct, move lv tok, compareFields, clear dc]
def scanBody (slot : Fin 4) : Stmt :=
  .seq ([pop tmp expct, copy expct goal, .inc expct, eat, pop tmp expct] ++
    List.replicate (if slot.val = 3 then 3 else 0) (.inc expct) ++ [eat])

def capture (slot : Fin 4) : Stmt :=
  let scan := loop goal true (scanBody slot)
  if slot.val = 2 then scan else
    let route := if slot.val = 0 then [false] else if slot.val = 1 then [true,false] else []
    seq ([clear goal, clear tmp, copy dc tmp] ++ route.map dictionaryPart ++ [scan])

def emit : Instruction → Stmt
  | .capture slot => capture slot
  | .reverse => exchange
  | .literal t => seq (List.replicate (t.arity + 1) (inc expct) ++ [eat] ++
      List.replicate t.tag (inc expct) ++ [eat])

open OpenTuring.Compiler.Source (PrefixTree SelectorPolicy SelectorSource)

/-- This dictionary fork uses the saved suffix instead of reading a selector. -/
def usesSuffix (keys : List Instruction) : Bool :=
  keys == [.literal ⟨0,4⟩, .literal ⟨2,4⟩]

/-- The saved suffix distinguishes right identity and associativity. -/
def selectorPolicy : SelectorPolicy Instruction :=
  SelectorPolicy.forPair (.literal ⟨0,4⟩) (.literal ⟨2,4⟩)

theorem selectorPolicy_source (keys : List Instruction) :
    selectorPolicy.source keys = if usesSuffix keys then .dictionarySuffix else .stream := rfl

namespace RowPaths

inductive Tree
  | done | token (i : Instruction) (rest : Tree) | read (rest : Tree)
  | test (suffix : Bool) (pos zero : Tree)
  deriving Inhabited

def Tree.code : Tree → Stmt
  | .done => .seq []
  | .token i t => .seq [emit i,t.code]
  | .read t => .seq [Search.read goal,t.code]
  | .test b x y => .branch (if b then tmp else goal) x.code y.code

def dispatch (suffix : Bool) : List Tree → Tree
  | [] => .done
  | [one] => one
  | one :: two :: rest => .test suffix (dispatch suffix (two :: rest)) one

def dispatchSource (source : SelectorSource) (arms : List Tree) : Tree :=
  match source with
  | .stream => .read (dispatch false arms)
  | .dictionarySuffix => dispatch true arms

/-- Exhaustion and terminals both emit nothing. A single arm needs no test. -/
def rowTree (fuel : Nat) (words : List (List Instruction)) : Tree :=
  selectorPolicy.compile .done (fun _ => .done) .token dispatchSource
    (PrefixTree.build fuel (words.map fun word => (word, ())))

end RowPaths

def trie (fuel : Nat) (words : List (List Instruction)) : Stmt :=
  (RowPaths.rowTree fuel words).code

def template (e : Equation) (suffixCount : Nat := 0) : List Instruction :=
  let lhs := (pattern e.1).instructions
  let rhs := (pattern e.2).instructions
  lhs.take (lhs.length - suffixCount) ++ [.reverse] ++ rhs.take (rhs.length - suffixCount)

def words : List (List Instruction) :=
  [template converse_nand 1, template right_identity, template product_assoc 2,
   template stage_equation, template guarded_bundle, template domain,
   template domain_closure, template boolean_right, template boolean_left, template membership_seed]

def program : Label → Stmt
  | .entry =>
    let restart := seq ([copy np pl, inc np, clear fr] ++ List.replicate 4 (inc fr))
    let produce := seq [pop pl tok, loop tok false (seq [inc guess, inc lv])]
    seq [branch pl (seq []) restart, produce, read goal, go .context]
  | .context =>
    let field := seq [pop lv expct, eat]
    branch goal (branch goal (seq [field,field, go .context]) (seq [exchange,go .rows])) (go .rows)
  | .rows =>
    let output := seq [clear goal, move fr expct, move lv tok, compareFields, clear dc]
    seq [read dc, trie (words.foldl (fun n w => max n w.length) 0) words, output,
      branch guess (branch guess (seq [inc fr, inc fr, move guess fr, go .entry]) halt) (go .entry)]

end I3_276.Search
