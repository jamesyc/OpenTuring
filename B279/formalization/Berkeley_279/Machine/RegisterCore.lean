/- Adapted from I3-276 at OpenTuring commit ef71a41a8fa406b5a0379bd6edfa68f98d7cc468.
   Original project license and notices are preserved in the package. -/
module
public import Berkeley_279.Machine.Frame
public import Berkeley_279.Machine.LocalTrace
@[expose] public section

namespace Berkeley_279.Native.RegisterCore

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
  if m = .inc then 8 + r else 18 + r

def endQ : Mode → Nat | .zero => 28 | _ => 27

def file (rs : Registers) : List Atom :=
  [.rep 9,.bit false] ++
    (List.range 9).flatMap (fun i => [.bit false,.bit true] ++ rs i) ++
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
private theorem all_cases : ∀ (m : Mode) (r : Fin 9), checkCase m r = true := by
  intro m
  cases m <;> decide +kernel

theorem apply_core (m : Mode) {r : Nat} (valid : r < 9) (left) :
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

end Berkeley_279.Native.RegisterCore
