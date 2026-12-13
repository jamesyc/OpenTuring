module
public import I3_276.Calibration.ModelReplay
public import I3_276.Machine.GraphExecution
public import I3_276.Machine.Startup
public import OpenTuring.RegisterMachine.Tape.UnaryDefinability
public import OpenTuring.Search.Arithmetic.PackedFrame

open OpenTuring (Store)

open OpenTuring.Arithmetic.Machine (replay_of_run)
@[expose] public section

open I3_276.Shared

open OpenTuring

namespace I3_276.VM.Model
open OpenTuring.Machine.Packed OpenTuring.Arithmetic.Machine
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

abbrev value (rs : Nat → M) (extra : M) (i : Nat) : M := layout.values rs extra i

abbrev setReg (rs : Nat → M) (r : Nat) (n : M) : Nat → M := OpenTuring.Store.set rs r n

noncomputable def registerCode (pc : String) (rs : Nat → M) (extra : M) : M :=
  code (frame pc 64 «variables») (value rs extra)

/-- Arbitrarily many internal machine steps from blank to a register state.
The spare width may also be nonstandard. -/
def At (pc : String) (rs : Nat → M) : Prop := ∃ slack : M, Reaches machine 0 (registerCode pc rs slack)

theorem inc (pc dst : String) (r : Nat) (hr : r < 11) (len : dst.length ≤ 64)
    (checked : verifySite pc (.inc r dst) = true) (rs : Nat → M) (atPC : At pc rs) :
    At dst (setReg rs r (rs r + 1)) :=
  layout.inc machine 64 (pc := controlBits pc) (dst := controlBits dst)
    hr (by simpa using len) (verifySite_model checked) atPC

theorem jump {pc dst : String} (checked : verifySite pc (.jmp dst) = true)
    (rs : Nat → M) (atPC : At pc rs) : At dst rs :=
  layout.jump machine 64 (pc := controlBits pc) (dst := controlBits dst)
    (verifySite_model checked) atPC

theorem dec_zero (pc nz dst : String) (r : Nat) (hr : r < 11)
    (checked : verifySite pc (.decNZ r dst nz) = true) (rs : Nat → M) (zero : rs r = 0)
    (atPC : At pc rs) : At dst rs :=
  layout.dec_zero machine 64 (pc := controlBits pc) (dst := controlBits dst)
    hr (verifySite_model checked).1 zero atPC

theorem dec_pos (pc dst z : String) (r : Nat) (hr : r < 11) (len : dst.length ≤ 64)
    (checked : verifySite pc (.decNZ r z dst) = true) (rs : Nat → M) (nonzero : rs r ≠ 0)
    (atPC : At pc rs) : At dst (setReg rs r (rs r - 1)) :=
  layout.dec_pos machine 64 (pc := controlBits pc) (dst := controlBits dst)
    hr (by simpa using len) (verifySite_model checked).2 nonzero atPC

theorem stop {pc : String} (checked : verifySite pc .halt = true) (rs : Nat → M) (atPC : At pc rs) :
    (haltsDef machine).val.Evalb (![] : Fin 0 → M) :=
  layout.stop machine 64 (pc := controlBits pc) (verifySite_model checked) atPC

set_option maxRecDepth 16384 in
theorem scheduler : At "" (fun _ => (0 : M)) := by
  let v : Nat → Nat := fun i => if i = 11 then 134 else 0
  have std : (frame "" 64 «variables»).decode v = schedulerFrame := by
    rfl
  have eqv : value (fun _ => (0 : M)) 134 = fun i => (v i : M) := by
    funext i
    by_cases isPad : i = 11 <;> simp [v,value,OpenTuring.RegisterMachine.DecoderFrame.UnaryLayout.values,layout,isPad]
  refine ⟨134,((106890 : Nat) : M),?_⟩
  unfold registerCode
  rw [eqv,layout.frame_cast,std]
  simpa only [encodeLiteral_blank,Nat.cast_zero] using
    (replay_of_run (M := M) machine blank_to_scheduler)

open OpenTuring.Compiler

/-- The reached-frame invariant is Sigma-one definable in the model's
arithmetic, for every fixed program address and register assignment. -/
theorem at_definable (pc : String) (mapping : Nat → (Fin 12)) :
    𝚺ᴬ₁-Predicate (fun w : M => At pc (fun i => Store.ofCode w (mapping i))) :=
  layout.reachable_definable machine 64 (controlBits pc) (fun i w => Store.ofCode w (mapping i))
    (fun i => Store.read_definable (mapping i))

end I3_276.VM.Model
