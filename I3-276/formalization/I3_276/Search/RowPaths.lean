module
public import I3_276.Search.Capture
public import I3_276.Proof.SourceTrials
public import OpenTuring.Calculus.GuardedEquations.Search.TrialFronts
open OpenTuring (Store)

@[expose] public section

open OpenTuring
namespace I3_276.Search.RowPaths
open OpenTuring.Calculus.RelationEquations OpenTuring.Machine.Packed
open OpenTuring.Calculus.RelationEquations.Guarded.Templates (Instruction)
open OpenTuring.Equational.SearchProgram (Scratch)
open Enumeration (Choice RouteStep)

def depth := words.foldl (fun n w => max n w.length) 0
def tree := rowTree depth words

theorem tree_source : tree.code = trie depth words := rfl

inductive Event
  | emit (i : Instruction) | read | test (suffix positive : Bool)
  deriving DecidableEq

def Tree.walk : Tree → List Bool → Option (List Event)
  | .done,[] => some []
  | .done,_::_ => none
  | .token i t,ds => (t.walk ds).map (.emit i :: ·)
  | .read t,ds => (t.walk ds).map (.read :: ·)
  | .test _ _ _,[] => none
  | .test b x _,true::ds => (x.walk ds).map (.test b true :: ·)
  | .test b _ y,false::ds => (y.walk ds).map (.test b false :: ·)

def directions (choice : Choice) : List Bool :=
  choice.route.flatMap RouteStep.directions

def events (c : Choice) : List Event := (tree.walk (directions c)).getD []

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
theorem walks (c : Choice) : tree.walk (directions c) = some (events c) := by cases c <;> rfl

def literals (ev : List Event) : List Instruction := ev.filterMap fun e => match e with
  | .emit i => some i | _ => none

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
theorem emits_row (c : Choice) : literals (events c) = c.sides.1 ++ [.reverse] ++ c.sides.2 := by cases c <;> rfl

inductive Step : Event → (Store Nat (Fin 12)) → (Store Nat (Fin 12)) → Prop
 | emit : Runs (Search.emit i) s .normal t → Step (.emit i) s t
 | read : Runs (Search.read goal) s .normal t → Step .read s t
 | pos : s (reg (if b then tmp else goal)) ≠ 0 → Step (.test b true) s (debit s (if b then tmp else goal))
 | zero : s (reg (if b then tmp else goal)) = 0 → Step (.test b false) s s

inductive Steps : List Event → (Store Nat (Fin 12)) → (Store Nat (Fin 12)) → Prop
 | nil : Steps [] s s
 | cons : Step e s t → Steps es t last → Steps (e::es) s last

theorem tree_runs {p : Tree} {ds es s t} (w : p.walk ds = some es) (hs : Steps es s t) :
    Runs p.code s .normal t := by
  induction p generalizing ds es s t with
  | done =>
    cases ds <;> simp [Tree.walk] at w
    subst es
    cases hs
    exact .nil _
  | token i p ih =>
    cases h : p.walk ds with
    | none => simp [Tree.walk,h] at w
    | some xs =>
      simp [Tree.walk,h] at w
      subst es
      cases hs with
      | cons first tail =>
        cases first with
        | emit run => exact .cons run (.cons (ih h tail) (.nil _))
  | read p ih =>
    cases h : p.walk ds with
    | none => simp [Tree.walk,h] at w
    | some xs =>
      simp [Tree.walk,h] at w
      subst es
      cases hs with
      | cons first tail =>
        cases first with
        | read run => exact .cons run (.cons (ih h tail) (.nil _))
  | test b x y ihx ihy =>
    cases ds with
    | nil => simp [Tree.walk] at w
    | cons d ds =>
      cases d
      · cases h : y.walk ds <;> simp [Tree.walk,h] at w
        subst es
        cases hs with
        | cons first tail => cases first with | zero h0 => exact .zero h0 (ihy h tail)
      · cases h : x.walk ds <;> simp [Tree.walk,h] at w
        subst es
        cases hs with
        | cons first tail => cases first with | pos h0 => exact .pos h0 (ihx h tail)

end I3_276.Search.RowPaths
