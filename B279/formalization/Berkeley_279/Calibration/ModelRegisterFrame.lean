/- Adapted from I3-276 at OpenTuring commit ef71a41a8fa406b5a0379bd6edfa68f98d7cc468.
   Original project license and notices are preserved in the package. -/
module
public import Berkeley_279.Calibration.ModelReplay
public import Berkeley_279.Machine.GraphHalting
public import OpenTuring.RegisterMachine.Tape.UnaryModelSimulation
public import OpenTuring.Search.Arithmetic.PackedFrame

open OpenTuring.Arithmetic.Machine (replay_of_run)
@[expose] public section

open Berkeley_279.Machine

open OpenTuring

namespace Berkeley_279.Native.Model
open OpenTuring.Machine.Packed OpenTuring.Arithmetic.Machine
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

abbrev value (rs : Nat → M) (extra : M) (i : Nat) : M := layout.values rs extra i

abbrev setReg (rs : Nat → M) (r : Nat) (n : M) : Nat → M := OpenTuring.Store.set rs r n

noncomputable def registerCode (pc : String) (rs : Nat → M) (extra : M) : M :=
  code (frame pc 55 «variables») (value rs extra)

/-- Arbitrarily many internal machine steps from blank to a register state.
The spare width may also be nonstandard. -/
def At (pc : String) (rs : Nat → M) : Prop := ∃ slack : M, Reaches mirrorMachine 0 (registerCode pc rs slack)

theorem inc (pc dst : String) (r : Nat) (hr : r < 9) (len : dst.length ≤ 55)
    (checked : verifySite pc (.inc r dst) = true) (rs : Nat → M) (atPC : At pc rs) :
    At dst (setReg rs r (rs r + 1)) :=
  layout.inc mirrorMachine 55 (pc := controlBits pc) (dst := controlBits dst)
    hr (by simpa using len) (verifySite_model checked) atPC

theorem jump {pc dst : String} (checked : verifySite pc (.jmp dst) = true)
    (rs : Nat → M) (atPC : At pc rs) : At dst rs :=
  layout.jump mirrorMachine 55 (pc := controlBits pc) (dst := controlBits dst)
    (verifySite_model checked) atPC

theorem dec_zero (pc nz dst : String) (r : Nat) (hr : r < 9)
    (checked : verifySite pc (.decNZ r dst nz) = true) (rs : Nat → M) (zero : rs r = 0)
    (atPC : At pc rs) : At dst rs :=
  layout.dec_zero mirrorMachine 55 (pc := controlBits pc) (dst := controlBits dst)
    hr (verifySite_model checked).1 zero atPC

theorem dec_pos (pc dst z : String) (r : Nat) (hr : r < 9) (len : dst.length ≤ 55)
    (checked : verifySite pc (.decNZ r z dst) = true) (rs : Nat → M) (nonzero : rs r ≠ 0)
    (atPC : At pc rs) : At dst (setReg rs r (rs r - 1)) :=
  layout.dec_pos mirrorMachine 55 (pc := controlBits pc) (dst := controlBits dst)
    hr (by simpa using len) (verifySite_model checked).2 nonzero atPC

theorem stop {pc : String} (checked : verifySite pc .halt = true) (rs : Nat → M) (atPC : At pc rs) :
    (haltsDef mirrorMachine).val.Evalb (![] : Fin 0 → M) :=
  layout.stop mirrorMachine 55 (pc := controlBits pc) (verifySite_model checked) atPC

set_option maxRecDepth 16384 in
theorem startup : At (Decoder.addr 21) (fun r => if r = 6 then (2 : M) else 0) := by
  let v : Nat → Nat := fun i => if i = 9 then 126 else if i = 6 then 2 else 0
  have standard : (frame (Decoder.addr 21) 55 «variables»).decode v = Decoder.startFrame := rfl
  have castValues : value (fun r => if r = 6 then (2 : M) else 0) 126 = fun i => (v i : M) := by
    funext i
    by_cases pad : i = 9 <;> by_cases reg : i = 6 <;> simp [v,value,OpenTuring.RegisterMachine.DecoderFrame.UnaryLayout.values,layout,pad,reg]
  refine ⟨126,((72604 : Nat) : M),?_⟩
  unfold registerCode
  rw [castValues,layout.frame_cast,standard]
  simpa only [encodeLiteral_blank,Nat.cast_zero] using
    (replay_of_run (M := M) mirrorMachine Decoder.blank_to_start)

end Berkeley_279.Native.Model
