/- Adapted from I3-276 at OpenTuring commit ef71a41a8fa406b5a0379bd6edfa68f98d7cc468.
   Original project license and notices are preserved in the package. -/
module
public import Berkeley_279.Machine.DecodeEdge
public import OpenTuring.Machine.Packed
public import OpenTuring.Machine.Simulation
public import OpenTuring.RegisterMachine.Renaming
@[expose] public section

open Berkeley_279.Machine

open OpenTuring

namespace Berkeley_279.Native
open OpenTuring.Machine.Packed

theorem checkStop_sound {src} (h : checkStop src = true) (v : Nat → Nat) :
    OpenTuring.PartialRun.Halts (OpenTuring.Machine.Packed.step mirrorMachine) (src.decode v) := by
  cases e : replay 500 src with
  | none => simp [checkStop,e] at h
  | some out =>
    obtain ⟨n, hrun⟩ := replay_sound e v
    have hq : out.q = 282 := by simpa [checkStop,e] using h
    have state : (out.decode v).state = 282 := by
      simp [OpenTuring.Machine.Tape.WordConfig.decode, facing, hq]; split <;> rfl
    exact ⟨n,_,hrun,by simp [step,state,show mirrorMachine.workingStates = 282 from rfl]⟩

def verifySiteNames (pc : List Char) : OpenTuring.RegisterMachine.Instruction Nat (List Char) → Bool
  | .inc r dst => Header.regCheck .inc r pc dst
  | .decNZ r z nz => Header.decCheck r pc z nz
  | .jmp dst => Header.jumpCheck pc dst
  | .halt => checkStop (frameNames pc 55 variables)

def verifySite (pc : String) (instr : Instruction) : Bool :=
  verifySiteNames pc.toList (instr.map id String.toList)

theorem verifySiteNames_eq (pc : List Char) (instr : OpenTuring.RegisterMachine.Instruction Nat (List Char)) :
    verifySiteNames pc instr = verifySite (String.ofList pc) (instr.map id String.ofList) := by
  cases instr <;> simp [verifySite, OpenTuring.RegisterMachine.Instruction.map]

/-- Instruction interface shared by the literal-tape and arithmetic-model interpretations. -/
abbrev SiteSemantics := OpenTuring.RegisterMachine.DecoderFrame.Site frame 55

abbrev TracedSite := SiteSemantics Trace (fun c => checkStop c = true)
abbrev ExecutesSite := SiteSemantics Realizes (fun c => ∀ v, OpenTuring.PartialRun.Halts (OpenTuring.Machine.Packed.step mirrorMachine) (c.decode v))

abbrev FirstSite := SiteSemantics FirstTrace (fun c => checkStop c = true)

theorem verifySite_first {pc instr} (ok : verifySite pc instr = true) : FirstSite pc instr := by
  cases instr <;> simp only [verifySite, verifySiteNames, OpenTuring.RegisterMachine.Instruction.map, id_eq] at ok
  case inc r dst =>
    simpa only [FirstSite,SiteSemantics,OpenTuring.RegisterMachine.DecoderFrame.Site,RegisterCore.input,RegisterCore.output,RegisterCore.growth,
      Nat.reduceAdd,frameNames_eq,String.ofList_toList] using Header.reg_sound (m := .inc) ok
  case decNZ r z nz =>
    obtain ⟨zero,pos⟩ := Bool.and_eq_true_iff.mp (Header.decCheck_eq .. ▸ ok)
    constructor
    · simpa only [FirstSite,SiteSemantics,OpenTuring.RegisterMachine.DecoderFrame.Site,RegisterCore.input,RegisterCore.output,RegisterCore.growth,
      Nat.reduceAdd,frameNames_eq,String.ofList_toList] using Header.reg_sound (m := .zero) zero
    · simpa only [FirstSite,SiteSemantics,OpenTuring.RegisterMachine.DecoderFrame.Site,RegisterCore.input,RegisterCore.output,RegisterCore.growth,
      Nat.reduceAdd,frameNames_eq,String.ofList_toList] using Header.reg_sound (m := .pos) pos
  case jmp dst =>
    simpa only [FirstSite,SiteSemantics,OpenTuring.RegisterMachine.DecoderFrame.Site,RegisterCore.input,RegisterCore.output,RegisterCore.growth,
      Nat.reduceAdd,frameNames_eq,String.ofList_toList] using Header.jump_sound ok variables
  case halt => simpa only [FirstSite, SiteSemantics, OpenTuring.RegisterMachine.DecoderFrame.Site, frameNames_eq, String.ofList_toList] using ok

theorem verifySite_trace {pc instr} (ok : verifySite pc instr = true) : TracedSite pc instr := by
  have h := verifySite_first ok
  cases instr with
  | inc | jmp => exact h.trace
  | decNZ => exact ⟨h.1.trace,h.2.trace⟩
  | halt => exact h

theorem verifySite_sound {pc instr} (ok : verifySite pc instr = true) : ExecutesSite pc instr := by
  have h := verifySite_trace ok
  cases instr with
  | inc | jmp => exact h.realizes
  | decNZ => exact ⟨h.1.realizes,h.2.realizes⟩
  | halt => exact checkStop_sound h

end Berkeley_279.Native
