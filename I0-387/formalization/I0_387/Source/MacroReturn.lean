module
public import I0_387.MacroProgram
public import I0_387.SourceControl
public import OpenTuring.Verification.Worklist

/-! Compare a compiled macro with source control flow up to its return label. -/
@[expose] public section
namespace I0_387Native.Program
open I0_387 OpenTuring.RegisterMachine.Observable

/-- At the return label, compare the next observable instruction. -/
def returnEdges (p q : Program Nat Nat) (exit finish : Nat) (x : Nat × Nat) : Option (List (Nat × Nat)) :=
  if x.1 == exit then if q x.2 == q finish then some [] else none
  else successors p q x

def sourceLetterCheck (c : Char) (first last : Nat) : Bool :=
  match MacroProgram.compile c with
  | none => false
  | some (entry, rows) =>
    OpenTuring.Verification.Worklist.check
      (returnEdges (fun a => rows[a]?) SourceControl.sourceStep 63 last) 150 (entry, first)

end I0_387Native.Program
