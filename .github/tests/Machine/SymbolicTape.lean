module
import OpenTuring.Machine.Tape.SymbolicRun
import OpenTuring.Machine.Tape.ModelReplay

set_option warningAsError true in
assert_not_imported I3_276.Literal

open OpenTuring.Machine.Packed OpenTuring.Machine.Tape OpenTuring.Arithmetic.Machine
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic

private def tiny : Machine ⟨1⟩ := Machine.ofLiteral ⟨1⟩ 1 0
private def tinyStandard : StandardMachine := Machine.ofLiteral .standard 1 0
private def start : WordConfig := ⟨0, true, [], [.bit false]⟩
private def finish : WordConfig := ⟨0, false, [.bit false], []⟩

example : Realizes tiny start finish :=
  Trace.realizes (symStep_sound (carryTicks := fun _ => 0) (by simp) (by simp))
    (searchAfterFirst_trace (show OpenTuring.PartialRun.searchAfterFirst (symStep tiny [] []) (fun c => !c.right) 1 start = some finish by decide))

example : Trace (symStep tiny [] []) start finish :=
  searchAfterFirst_trace (show OpenTuring.PartialRun.searchAfterFirst (symStep tiny [] []) (fun c => !c.right) 1 start = some finish by decide)

example {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] :
    OpenTuring.Machine.Tape.Model.RealizesIn (M := M) tinyStandard start finish :=
  OpenTuring.Machine.Tape.Model.trace_model
    (OpenTuring.Machine.Tape.Model.symbolic_step (by simp) (by simp))
    (searchAfterFirst_trace (show OpenTuring.PartialRun.searchAfterFirst (symStep tinyStandard [] []) (fun c => !c.right) 1 start = some finish by decide))

example {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
    (v : Nat → Nat) (tail : Nat) :
    OpenTuring.Machine.Tape.Model.wordAfter (fun i => (v i : M)) [.bit true, .rep 0] (tail : M) =
      (packAfter v [.bit true, .rep 0] tail : M) :=
  OpenTuring.Machine.Tape.Model.wordAfter_cast v _ tail
