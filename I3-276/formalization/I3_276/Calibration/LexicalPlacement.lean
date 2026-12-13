module
public import I3_276.Calibration.ProgramLayout
public import I3_276.Search.ConcreteLayout
@[expose] public section

open OpenTuring

namespace I3_276.Lexical
open OpenTuring.Compiler
open OpenTuring.Equational
open Search (Code Layout labelPC program)
open Lowers (placementRules)

/-- A list of closed fragments with matching endpoints. The empty list emits no code. -/
inductive Blocks (c : Code) : List (Program (Fin 12)) → Nat → Nat → Prop
  | nil (i) : Blocks c [] i i
  | cons : Block c p i j → Blocks c ps j t → Blocks c (p::ps) i t

theorem Blocks.append {c i j t ps qs} (a : Blocks c ps i j) (b : Blocks c qs j t) :
    Blocks c (ps ++ qs) i t := by
  induction a with
  | nil => exact b
  | cons h _ ih => exact .cons h (ih b)

theorem Blocks.block {c i j ps} (a : Blocks c ps i j) : Block c (Source.block ps) i j := by
  induction a with
  | nil => exact fun _ e => .escape e.symm
  | cons h rest ih => cases rest with
    | nil => exact h
    | cons => exact h.seq ih

theorem blocks_of_layout {c i j ps qs} (a : List.Forall₂ Lowers ps qs)
    (h : Layout c (.seq ps) i j) : Blocks c qs i j := by
  induction a generalizing i with
  | nil => exact empty_eq h ▸ .nil _
  | cons p _ ih =>
    obtain ⟨m,x,xs⟩ := splitCons h
    exact .cons (p x) (ih xs)

/-- The two decrement tests consume the context length in pairs. Their three exits
are the row dispatcher, exchange, and the back edge after the second field. -/
theorem context_block {c j} (h : Layout c (program .context) (labelPC .context) j) :
    Block c SearchProgram.contextScan (labelPC .context) (labelPC .rows) := by
  obtain ⟨a,z,row,pos,zero⟩ := splitBranch h
  obtain rfl := go_eq zero
  obtain ⟨b,e,row₂,fields,swap⟩ := splitBranch pos
  obtain ⟨m,f₁,fs⟩ := splitCons fields
  obtain ⟨ctx,f₂,back⟩ := splitCons fs
  obtain rfl := go_eq (single_eq back)
  obtain ⟨rows,ex,toRows⟩ := splitCons swap
  obtain rfl := go_eq (single_eq toRows)
  intro k hk
  apply Placed.seq (j := a) (Placed.dec ?_)
    (.seq (j := e) (.seq (j := b) (Placed.dec ?_)
      (.seq (j := labelPC .context) (((placementRules.field f₁).seq (placementRules.field f₂)) _ rfl)
        (.repeatAt rfl))) (placementRules.exchange ex _ hk))
  · simpa [left,Flow.fromLeft,hk] using row
  · exact row₂

theorem accept_block {c i j} (h : Layout c Search.gateFragment i j) :
    Block c SearchProgram.accept i (labelPC .entry) := by
  obtain ⟨a,z,row,pos,zero⟩ := splitBranch h
  obtain rfl := go_eq zero
  obtain ⟨m,e,row₂,march,stop⟩ := splitBranch pos
  obtain ⟨m₁,h₁,rest⟩ := splitCons march
  obtain ⟨m₂,h₂,rest⟩ := splitCons rest
  obtain ⟨start,move,back⟩ := splitCons rest
  obtain rfl := go_eq (single_eq back)
  have stopRow : c.row e = some .halt := by cases stop; assumption
  have test : Block c (Source.ifZeroElseDecrement SearchProgram.gues Source.halt) a m :=
    Lowers.ifZeroElseDecrement (fun h _ _ => by cases h; apply Placed.halt; assumption)
      (r := Search.guess) (.branch (by decide) row₂ .nil (.halt stopRow))
  intro k hk
  apply Placed.seq (j := a) (Placed.dec ?_) ((test.seq ((Lowers.inc _ h₁).seq
    ((Lowers.inc _ h₂).seq (placementRules.move _ _ move)))) _ hk)
  simpa [left,Flow.fromLeft,hk] using row

/-- Any code carrying layouts for the three labelled search phases also implements
the lexical program used by the model-finite PA proof. The decision tree is used
once through the general structural theorem for all row trees. -/
theorem program_placed {c} (placed : ∀ l, Layout c (program l) (labelPC l) c.size) :
    Placed c ModelSearch.main (labelPC .entry) (fun _ => labelPC .entry) := by
  obtain ⟨a,restart,s₁⟩ := splitCons (placed .entry)
  obtain ⟨b,produce,s₂⟩ := splitCons s₁
  obtain ⟨ctx,goal,goCtx⟩ := splitCons s₂
  obtain rfl := go_eq (single_eq goCtx)
  obtain ⟨d,dc,r₁⟩ := splitCons (placed .rows)
  obtain ⟨e,rows,r₂⟩ := splitCons r₁
  obtain ⟨gate,output,last⟩ := splitCons r₂
  change Layout c (Search.trie Search.RowPaths.depth Search.words) d e at rows
  rw [← Search.RowPaths.tree_source] at rows
  have tail := (blocks_of_layout placementRules.output_list output).append
    (.cons (accept_block (single_eq last)) (.nil _))
  have all : Blocks c _ (labelPC .entry) (labelPC .entry) :=
    .cons (Lowers.ifZeroElseDecrement placementRules.restart restart) (.cons (placementRules.produce produce)
      (.cons (placementRules.read _ goal) (.cons (context_block (placed .context))
      (.cons (placementRules.read _ dc) (.cons (Lowers.tree _ rows) tail)))))
  exact all.block _ rfl

theorem lexical_placed : Placed Search.sourceCode ModelSearch.main
    (labelPC .entry) (fun _ => labelPC .entry) := program_placed Search.concrete_layout

end I3_276.Lexical
