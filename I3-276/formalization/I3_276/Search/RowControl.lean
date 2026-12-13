module
public import I3_276.Search.RowPaths
open OpenTuring (Store)

@[expose] public section

open OpenTuring
namespace I3_276.Search.RowPaths
open OpenTuring.Calculus.RelationEquations OpenTuring.Machine.Packed
open OpenTuring.Calculus.RelationEquations.Guarded.Templates (Instruction)
open OpenTuring.Equational.SearchProgram (Scratch FrontBounds scanLoopEffect bias scanMatch markedIf wordEffect)
open Enumeration (Choice RouteStep SelectorTree referenceTree selectorDepth selectReference)

inductive Value
  | zero | initial | field (depth : Nat) | after (slot : Fin 4) | pred (v : Value)
  deriving DecidableEq,Repr

def suffix : Nat → Nat → Nat
  | 0,w => w
  | n+1,w => (OpenTuring.Encoding.Pairing.Cantor.unpair (suffix n w)).2

def Value.eval (dict stream initial : Nat) : Value → Nat
  | .zero => 0
  | .initial => initial
  | .field n => (OpenTuring.Encoding.Pairing.Cantor.unpair (suffix n stream)).1
  | .after i => (OpenTuring.Equational.scanRaw (bias i) ((PackedCaptures.coordinates dict).coordinate i) 1).2
  | .pred v => eval dict stream initial v - 1

structure Registers where
  level : Nat
  g : Value
  t : Value
  deriving DecidableEq,Repr

def start : Registers := ⟨0,.zero,.initial⟩

abbrev Gate := Bool × Value

def Gate.holds (dict stream init : Nat) (h : Gate) : Prop :=
  if h.1 then h.2.eval dict stream init ≠ 0 else h.2.eval dict stream init = 0

def update : Event → Registers → Option (List Gate × Registers)
  | .read,a => if a.g = .zero then some ([],{a with g := .field a.level, level := a.level+1}) else none
  | .test b d,a =>
    let v := if b then a.t else a.g
    let w := if d then Value.pred v else .zero
    some ([(d,v)],if b then {a with t := w} else {a with g := w})
  | .emit (.capture i),a =>
    if i = 2 ∧ (a.t ≠ .after 1 ∨ a.g ≠ .zero) then none
    else some ([],{a with t := .after i, g := .zero})
  | .emit _,a => some ([],a)

def check : List Event → Registers → Option (List Gate × Registers)
  | [],a => some ([],a)
  | e::es,a => do
    let (pre,b) ← update e a
    let (post,c) ← check es b
    return (pre++post,c)

def gatesForSelector (level index : Nat) (isLast : Bool) : List Gate :=
  let vals := List.range (index + if isLast then 0 else 1)
  vals.map fun n => (decide (n < index), n.repeat Value.pred (.field level))

def routeGates (level : Nat) : List RouteStep → List Gate
  | [] => []
  | .stream index last :: rest =>
    gatesForSelector level index last ++ routeGates (level + 1) rest
  | .dictionary nonzero :: rest => (nonzero, Value.after 0) :: routeGates level rest

def gates (choice : Choice) : List Gate := routeGates 0 choice.route

def levels (choice : Choice) : Nat := choice.prefixPath.length

def checked (c : Choice) := (check (events c) start).getD ([],start)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 16000000 in
theorem certificate (c : Choice) : check (events c) start = some (checked c) ∧
    (checked c).1 = gates c ∧ (checked c).2.level = levels c := by cases c <;> exact ⟨rfl,rfl,rfl⟩

theorem selected_gates (dict stream init : Nat) :
    let (c,rest) := Enumeration.choose dict stream
    (∀ z ∈ gates c, Gate.holds dict stream init z) ∧ suffix (levels c) stream = rest := by
  generalize h : OpenTuring.Encoding.Pairing.Cantor.unpair stream = p
  obtain ⟨a,r⟩ := p
  generalize j : OpenTuring.Encoding.Pairing.Cantor.unpair r = p
  obtain ⟨b,s⟩ := p
  generalize k : OpenTuring.Encoding.Pairing.Cantor.unpair s = p
  obtain ⟨c,t⟩ := p
  have afterEq : (Value.after 0).eval dict stream init = TokenTrial.afterA dict := rfl
  rcases a with _|_|_|_|a <;> rcases b with _|_|b <;> cases c <;>
    by_cases af : TokenTrial.afterA dict = 0 <;>
    simp [Enumeration.choose,selectReference,Except.toOption,referenceTree,selectorDepth,OpenTuring.Compiler.Source.selectArm,h,j,k,af,
      gates,routeGates,levels,Choice.prefixPath,Choice.route,RouteStep.digit,List.filterMap,gatesForSelector,List.range_succ,Nat.repeat,
      suffix,Gate.holds,afterEq,Value.eval] <;>
    simpa [TokenTrial.afterA,bias,PackedCaptures.coordinates,OpenTuring.Equational.Dictionary.coordinate] using af

end I3_276.Search.RowPaths
