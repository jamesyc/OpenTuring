/- Adapted from I3-276 at OpenTuring commit ef71a41a8fa406b5a0379bd6edfa68f98d7cc468.
   Original project license and notices are preserved in the package. -/
module
public import Berkeley_279.Machine.RegisterGraph
public import OpenTuring.RegisterMachine.Tape.UnarySimulation
public import OpenTuring.RegisterMachine.Basic
@[expose] public section

open Berkeley_279.Machine

open OpenTuring

namespace Berkeley_279.Native
open OpenTuring.Machine.Packed
open OpenTuring.Machine.Tape.WordConfig (decode)
def PositiveReach (a b : Configuration) : Prop := ∃ n, 0 < n ∧ OpenTuring.PartialRun.advance (OpenTuring.Machine.Packed.step mirrorMachine) a n = some b

theorem positive_edge {pc rs dst} (h : FirstTrace (frame pc 55 rs) dst)
    (v : Nat → Nat) : PositiveReach (decode (frame pc 55 rs) v) (decode dst v) := by
  let c := frame pc 55 rs
  obtain ⟨b,xs,hfront⟩ := layout.first_bit (controlBits pc) (show 0 < 55 by decide) rs
  have valid : c.q < mirrorMachine.workingStates := by change 106 < 282; decide
  let t := moveBit c.q c.right c.rear b xs
  have first : symStep c = some t := by
    change c.front = .bit b :: xs at hfront
    simp [symStep, OpenTuring.Machine.Tape.symStep, hfront, valid, t]
  have physical : step mirrorMachine (decode c v) = some (decode t v) := by
    simpa only [OpenTuring.Machine.Tape.WordConfig.decode, show c.front = .bit b :: xs from hfront, pack] using
      moveBit_sound valid c.right c.rear b xs v
  obtain ⟨u,stepTo,path⟩ := h
  have same : t = u := Option.some.inj (first.symm.trans stepTo)
  subst u
  obtain ⟨n,hn⟩ := Trace.realizes path v
  exact ⟨n+1,Nat.zero_lt_succ _,by rw [OpenTuring.PartialRun.advance,physical]; exact hn⟩

def Valid : Instruction → Prop
  | .inc r dst => r < 9 ∧ dst.length ≤ 55
  | .decNZ r _ nz => r < 9 ∧ nz.length ≤ 55
  | _ => True

instance (instr : Instruction) : Decidable (Valid instr) := by
  cases instr <;> unfold Valid <;> infer_instance

theorem valid_of_verifySite {pc instr} (h : verifySite pc instr = true) : Valid instr := by
  cases instr with
  | inc r dst =>
    simp only [verifySite, verifySiteNames, OpenTuring.RegisterMachine.Instruction.map, id_eq,
      Header.regCheck, OpenTuring.RegisterMachine.DecoderFrame.PackedDecoder.regCheck, Bool.and_eq_true, decide_eq_true_eq, String.length_toList] at h
    exact ⟨h.1.1.1, h.1.2⟩
  | decNZ r z nz =>
    simp only [verifySite, verifySiteNames, OpenTuring.RegisterMachine.Instruction.map, id_eq,
      Header.decCheck_eq, Header.regCheck, OpenTuring.RegisterMachine.DecoderFrame.PackedDecoder.regCheck, Bool.and_eq_true, decide_eq_true_eq,
      String.length_toList] at h
    exact ⟨h.2.1.1.1, h.2.1.2⟩
  | jmp | halt => trivial

end Berkeley_279.Native
