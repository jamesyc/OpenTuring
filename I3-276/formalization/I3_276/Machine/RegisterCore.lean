module
public import I3_276.Machine.Frame
public import I3_276.Machine.LocalTrace
@[expose] public section

namespace I3_276.VM.RegisterCore

inductive Mode | inc | zero | pos deriving DecidableEq

def input (m : Mode) (r : Nat) : Registers :=
  match m with
  | .inc => variables
  | .zero => OpenTuring.Store.set variables r []
  | .pos => OpenTuring.Store.set variables r [.bit true,.rep r]

def output (m : Mode) (r : Nat) : Registers :=
  match m with
  | .inc => OpenTuring.Store.set variables r [.bit true,.rep r]
  | .zero => OpenTuring.Store.set variables r []
  | .pos => variables

def growth : Mode → Nat | .zero => 0 | _ => 1

def startQ (m : Mode) (r : Nat) : Nat :=
  (if m = .inc then [56,22,36,51,63,19,31,45,42,57,34]
    else [28,43,10,14,25,23,37,52,18,30,44])[r]?.getD 276

def endQ : Mode → Nat | .zero => 71 | _ => 83

def file (rs : Registers) : List Atom :=
  [.rep 11,.bit false] ++
    (List.range 11).reverse.flatMap (fun i => [.bit false,.bit true] ++ rs i) ++
    List.replicate 4 (.bit false)

def enter (m : Mode) (r : Nat) : WordConfig := ⟨startQ m r,true,[],file (input m r)⟩
def exit (m : Mode) (r : Nat) : WordConfig :=
  ⟨endQ m,false,List.replicate (growth m) (.bit true) ++ file (output m r),[]⟩

def checkCase (m : Mode) (r : Nat) : Bool :=
  match searchLocal (fun s => s.front.isEmpty && !s.right) 119 (enter m r) with
  | none => false
  | some s => !s.right && s.front.isEmpty && samePose s (exit m r)

/-- The register microprogram has one positive, one zero and one increment
case per register. The unexamined control word can be put back afterward. -/
private theorem all_cases : ∀ (m : Mode) (r : Fin 11), checkCase m r = true := by
  intro m
  cases m <;> decide +kernel

theorem apply_core (m : Mode) {r : Nat} (valid : r < 11) (left) :
    Trace (extend (enter m r) left []) (extend (exit m r) left []) := by
  have checked := all_cases m ⟨r,valid⟩
  cases e : searchLocal (fun s => s.front.isEmpty && !s.right) 119 (enter m r) with
  | none => simp [checkCase,e] at checked
  | some s =>
    refine .trans (searchLocal_trace e left []) (.same ?_)
    rcases s with ⟨q,d,back,front⟩
    cases d <;> simp [checkCase,e] at checked
    obtain ⟨rfl,ok⟩ := checked
    simpa [samePose,extend,exit] using ok

end I3_276.VM.RegisterCore
