module
public import Berkeley_279.Machine.DecoderData
public import Berkeley_279.Machine.GraphExecution
public import OpenTuring.RegisterMachine.Decoder
@[expose] public section

namespace Berkeley_279.Native.Decoder

open OpenTuring.RegisterMachine

/-- The inherited five exceptional addresses are retained exactly. -/
def logicalAddress (i : Nat) : List Bool :=
  match i with
  | 22 => [true,false,false,false,true,false,false,true]
  | 23 => [true,false,false,false,true,false,true]
  | 24 => [true,false,false,false,true,false,true,true]
  | 25 => [true,false,false,false,true,false,true,true,true]
  | 27 => [true,false,false,false,true]
  | _ => (graph.sitePath? i).getD []

/-- Physical address bits complement the binary-tree branch labels. -/
def addrNames (i : Nat) : List Char :=
  (logicalAddress i).map fun b => if b then '0' else '1'

def addr (i : Nat) : String :=
  String.ofList (addrNames i)

/-- Instruction at a native site, with the original clear-loop bypass only
where it occurs in the recorded native source. -/
def finiteCommand (i : Fin graph.size) : OpenTuring.RegisterMachine.Instruction (Fin 9) (Fin graph.size) :=
  if (nativeSites >>> i.val) % 2 == 1 then graph.inlineWithFallback physicalRegister (fun _ => .halt) i
  else graph.programWithFallback physicalRegister (fun _ => .halt) i

def cmd (i : Nat) : OpenTuring.RegisterMachine.Instruction Nat Nat :=
  if h : i < graph.size then (finiteCommand ⟨i,h⟩).map Fin.val Fin.val else .halt

abbrev program : Program Nat Nat := cmd

def decode : OpenTuring.RegisterMachine.Instruction Nat Nat → Berkeley_279.Native.Instruction :=
  Instruction.map id addr

/-- Every resolved destination is inside the finite graph. This theorem does
not assert that a missing instruction resolved; that is checked separately. -/
theorem targets_valid (i : Nat) : SuccessorsSatisfy (· < count) (cmd i) := by
  unfold cmd
  split
  next h =>
    have bound (n : Fin graph.size) : n.val < count := by simpa only [graph_size] using n.isLt
    cases finiteCommand ⟨i,h⟩ <;>
      simp only [Instruction.map, SuccessorsSatisfy, bound, and_self]
  next => trivial

/-- Verify the finite decoder traversals; the uniform arithmetic proof is
shared by all sites and all natural register magnitudes. -/
def siteCheck (i : Nat) : Bool :=
  (graph.instruction? physicalRegister i).isSome &&
  verifySiteNames (addrNames i) ((cmd i).map id addrNames)

theorem siteCheck_sound {i : Nat} (ok : siteCheck i = true) :
    verifySite (addr i) (decode (cmd i)) = true ∧ Valid (decode (cmd i)) := by
  have decoded : ((cmd i).map id addrNames).map id String.ofList = decode (cmd i) := by
    cases cmd i <;> rfl
  have verified := (Bool.and_eq_true_iff.mp ok).2
  rw [verifySiteNames_eq, decoded] at verified
  exact ⟨verified, valid_of_verifySite verified⟩

end Berkeley_279.Native.Decoder
