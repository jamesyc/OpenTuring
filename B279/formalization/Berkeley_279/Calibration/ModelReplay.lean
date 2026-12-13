/- Adapted from I3-276 at OpenTuring commit ef71a41a8fa406b5a0379bd6edfa68f98d7cc468.
   Original project license and notices are preserved in the package. -/
module
public import Berkeley_279.Machine.RegisterGraph
public import OpenTuring.Machine.Tape.ModelReplay
@[expose] public section

namespace Berkeley_279.Native.Model
open Berkeley_279.Machine OpenTuring.Machine.Packed OpenTuring.Arithmetic.Machine
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
export OpenTuring.Machine.Tape.Model (pose word code)

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

theorem straight {q : Nat} {dir : Bool} (listed : (q,dir) ∈ straightRows)
    (n rear front : M) :
    Reaches mirrorMachine (pose q dir rear (repeatBit true n front))
      (pose q dir (repeatBit true n rear) front) := by
  have h := List.all_eq_true.mp checkedStraight _ listed
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  exact OpenTuring.Machine.Tape.Model.straight h.1 h.2 n rear front

private theorem carry_one (x y : M) :
    Reaches mirrorMachine (fromLeft 5 (pushBit true y) (pushBit false x))
      (fromLeft 5 y (pushBit false (pushBit true x))) := by
  rw [fromLeft_pushBit]
  have a := Reaches.step_right (m := mirrorMachine) (q := 5) (target := 5) (read := true) (write := true)
    (by decide) (by decide +kernel) y (pushBit false x)
  have b := Reaches.step_left (m := mirrorMachine) (q := 5) (target := 4) (read := false) (write := false)
    (by decide) (by decide +kernel) (pushBit true y) x
  have c := Reaches.step_right (m := mirrorMachine) (q := 4) (target := 1) (read := true) (write := true)
    (by decide) (by decide +kernel) y (pushBit false x)
  have d := Reaches.step_left (m := mirrorMachine) (q := 1) (target := 3) (read := false) (write := true)
    (by decide) (by decide +kernel) (pushBit true y) x
  have e := Reaches.step_left (m := mirrorMachine) (q := 3) (target := 5) (read := true) (write := false)
    (by decide) (by decide +kernel) y (pushBit true x)
  rw [fromLeft_pushBit] at b d
  exact a.trans (b.trans (c.trans (d.trans e)))

abbrev RealizesIn := OpenTuring.Machine.Tape.Model.RealizesIn (M := M) mirrorMachine

theorem symbolic_step {c t} (ok : symStep c = some t) : RealizesIn (M := M) c t :=
  OpenTuring.Machine.Tape.Model.symbolic_step straight (fun listed => by
    obtain rfl := List.mem_singleton.mp listed
    exact OpenTuring.Machine.Tape.Model.carry carry_one) ok

theorem trace_model {a b} (path : Trace a b) : RealizesIn (M := M) a b :=
  OpenTuring.Machine.Tape.Model.trace_model symbolic_step path

theorem verifyStop_model {src} (ok : checkStop src = true) (v : Nat → M) :
    ∃ out : WordConfig, out.q = 282 ∧ Reaches mirrorMachine (code src v) (code out v) := by
  cases e : replay 500 src with
  | none => simp [checkStop,e] at ok
  | some out => exact ⟨out,by simpa [checkStop,e] using ok,
      trace_model (OpenTuring.Machine.Tape.searchAfterFirst_trace e) v⟩

abbrev ExecutesIn := SiteSemantics (RealizesIn (M := M))
  (fun src => ∀ v : Nat → M, ∃ out : WordConfig, out.q = 282 ∧
    Reaches mirrorMachine (code src v) (code out v))

/-- The same finite decoder certificates work over every internal arithmetic model. -/
theorem verifySite_model {pc instr} (ok : verifySite pc instr = true) : ExecutesIn (M := M) pc instr := by
  have path := verifySite_trace ok
  cases instr with
  | inc | jmp => exact trace_model path
  | decNZ => exact ⟨trace_model path.1,trace_model path.2⟩
  | halt => exact verifyStop_model path

end Berkeley_279.Native.Model
