module
public import I3_276.Machine.FastHeader
public import I3_276.Machine.RegisterCore
@[expose] public section

namespace I3_276.VM.Header
open RegisterCore

def entry (pc : List Char) : State :=
  ⟨78,true, packBits [true,false,true,true,true,true,true,false,false],
    packBits (pc.map (· == '1') ++ List.replicate (64-pc.length) true)⟩

theorem entry_frame (pc : List Char) (rs : Registers) (n : Nat) (length : pc.length ≤ 64) :
    extend (entry pc).window [] (List.replicate n (.bit true) ++ file rs) =
    frameNames pc (64+n) rs := by
  have len : 64+n-pc.length = (64-pc.length)+n := by omega
  simp [entry,State.window,extend,bits_pack,layout,len,file,frameNames,
    OpenTuring.RegisterMachine.DecoderFrame.UnaryLayout.frameAtLeast, OpenTuring.RegisterMachine.DecoderFrame.UnaryLayout.schema, OpenTuring.RegisterMachine.DecoderFrame.Schema.assemble, controlBits,
    OpenTuring.RegisterMachine.DecoderFrame.UnaryLayout.registers,
    List.append_assoc,List.map_map,Function.comp_def]
  rw [← List.append_assoc,List.replicate_append_replicate]

def root (s : State) : Bool := s.q == 78 && s.dir

def jumpAt (source dst : State) : Bool :=
  match advance source >>= fastSeek root 200 with
  | none => false
  | some s => decide (s = dst)

def jumpCheck (pc dst : List Char) : Bool :=
  pc.length ≤ 64 && dst.length ≤ 64 && jumpAt (entry pc) (entry dst)

theorem jump_sound {pc dst} (ok : jumpCheck pc dst = true) (rs : Registers) :
    FirstTrace (frameNames pc 64 rs) (frameNames dst 64 rs) := by
  simp only [jumpCheck,jumpAt,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨srcLen,dstLen⟩,ok⟩ := ok
  cases f : advance (entry pc) with
  | none => simp [f] at ok
  | some first =>
    cases s : fastSeek root 200 first with
    | none => simp [f,s] at ok
    | some found =>
      obtain rfl : found = entry dst := by simpa [f,s] using ok
      simpa [← entry_frame pc rs 0 srcLen,← entry_frame dst rs 0 dstLen] using
        (show FirstTrace _ _ from ⟨_,symStep_extend (advance_sound f) [] (file rs),fastSeek_trace s [] (file rs)⟩)

def boundary (s : State) : Bool := s.dir && s.front == 1

private theorem entry_not_boundary (pc : List Char) : boundary (entry pc) = false := by
  cases pc with
  | nil => decide +kernel
  | cons c cs =>
    simp only [boundary,entry,List.map_cons,List.cons_append,packBits,Bool.true_and,beq_eq_false_iff_ne]
    have h := pack_pos (cs.map (· == '1') ++ List.replicate (64-(c::cs).length) true)
    unfold push
    omega

def fromCore (m : Mode) (left : Nat) : State := ⟨endQ m,false,1,left⟩

def regAt (m : Mode) (r : Nat) (inbound : Option State) (dst : State) : Bool :=
  match inbound with
  | none => false
  | some u =>
    boundary u && u.q == startQ m r &&
    match fastSeek root 200 (fromCore m u.rear) with
    | none => false
    | some t => decide (t = dst)

def regCheck (m : Mode) (r : Nat) (pc dst : List Char) : Bool :=
  r < 11 && pc.length ≤ 64 && dst.length ≤ 64 &&
    regAt m r (fastSeek boundary 200 (entry pc)) (entry dst)

/-- Verification of one address comprises two traversals of the fixed binary
header. The entire operation on arbitrary unary registers is the shared core. -/
theorem reg_sound {m r pc dst} (ok : regCheck m r pc dst = true) :
    FirstTrace (frameNames pc 64 (input m r)) (frameNames dst (64+growth m) (output m r)) := by
  simp only [regCheck,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨hr,sl⟩,dl⟩,ok⟩ := ok
  cases en : fastSeek boundary 200 (entry pc) with
  | none => simp [regAt,en] at ok
  | some u =>
    cases ex : fastSeek root 200 (fromCore m u.rear) with
    | none => simp [regAt,en,ex] at ok
    | some t =>
      simp only [regAt,en,ex,boundary,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
      obtain ⟨⟨⟨hd,hf⟩,hq⟩,rfl⟩ := ok
      have pre := fastSeek_first (entry_not_boundary pc) en [] (file (input m r))
      have core := apply_core m hr (bits u.rear)
      have post := fastSeek_trace ex [] (List.replicate (growth m) (.bit true) ++ file (output m r))
      rw [← entry_frame pc (input m r) 0 sl,← entry_frame dst (output m r) _ dl]
      have empty : bits 1 = [] := bits_pack []
      simpa [State.window,hd,hq,hf,extend,fromCore,enter,exit,empty] using
        pre.trans (by
          simpa only [State.window,hd,hq,hf,extend,fromCore,enter,exit,empty,List.nil_append,List.append_nil,
            Bool.false_eq_true,ite_true,ite_false] using core.trans (by
              simpa [State.window,fromCore,extend,exit,empty] using post))

end I3_276.VM.Header
