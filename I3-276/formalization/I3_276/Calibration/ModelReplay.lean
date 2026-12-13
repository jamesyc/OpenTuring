module
public import I3_276.Calibration.ModelScan
public import I3_276.Machine.RegisterGraph
@[expose] public section

namespace I3_276.VM.Model

open I3_276.Shared

open OpenTuring.Machine.Packed OpenTuring.Arithmetic.Machine
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

abbrev RealizesIn := OpenTuring.Machine.Tape.Model.RealizesIn (M := M) machine

theorem symbolic_step {c t} (ok : symStep c = some t) : RealizesIn (M := M) c t :=
  OpenTuring.Machine.Tape.Model.symbolic_step straight (fun listed => by
    obtain rfl := List.mem_singleton.mp listed
    exact carry) ok

theorem trace_model {a b} (path : Trace a b) : RealizesIn (M := M) a b :=
  OpenTuring.Machine.Tape.Model.trace_model symbolic_step path

theorem replay_in_model {n c t} (h : replay n c = some t) : RealizesIn (M := M) c t :=
  trace_model (OpenTuring.Machine.Tape.searchAfterFirst_trace h)

theorem verifyStop_model {src} (h : checkStop src = true) (v : Nat → M) :
    ∃ out : WordConfig, out.q = 276 ∧ Reaches machine (code src v) (code out v) := by
  cases e : replay 500 src with
  | none => simp [checkStop,e] at h
  | some out => exact ⟨out, by simpa [checkStop,e] using h, replay_in_model e v⟩

def ExecutesIn (pc : String) : Instruction → Prop
  | .inc r dst =>
    RealizesIn (M := M) (frame pc 64 VM.variables) (frame dst 65 (OpenTuring.Store.set VM.variables r [.bit true,.rep r]))
  | .decNZ r z nz =>
    let empty := OpenTuring.Store.set VM.variables r []
    RealizesIn (M := M) (frame pc 64 empty) (frame z 64 empty) ∧
    RealizesIn (M := M) (frame pc 64 (OpenTuring.Store.set VM.variables r [.bit true,.rep r])) (frame nz 65 VM.variables)
  | .jmp dst => RealizesIn (M := M) (frame pc 64 VM.variables) (frame dst 64 VM.variables)
  | .halt => ∀ v : Nat → M, ∃ out : WordConfig, out.q = 276 ∧
      Reaches machine (code (frame pc 64 VM.variables) v) (code out v)

theorem verifySite_model {pc instr} (ok : verifySite pc instr = true) : ExecutesIn (M := M) pc instr := by
  have path := verifySite_trace ok
  cases instr with
  | inc r dst => exact trace_model path
  | decNZ r z nz => exact ⟨trace_model path.1,trace_model path.2⟩
  | jmp dst => exact trace_model path
  | halt => exact verifyStop_model path

end I3_276.VM.Model
