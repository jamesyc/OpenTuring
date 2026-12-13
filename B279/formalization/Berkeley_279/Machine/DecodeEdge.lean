/- Adapted from I3-276 at OpenTuring commit ef71a41a8fa406b5a0379bd6edfa68f98d7cc468.
   Original project license and notices are preserved in the package. -/
module
public import Berkeley_279.Machine.FastHeader
public import Berkeley_279.Machine.RegisterCore
@[expose] public section

namespace Berkeley_279.Native.Header
open RegisterCore

def entry (pc : List Char) : State :=
  ⟨106,true, packBits [false,true,true,true,true,true,true,false],
    packBits (pc.map (· == '1') ++ List.replicate (55-pc.length) true)⟩

theorem entry_frame (pc : List Char) (rs : Registers) (n : Nat) (length : pc.length ≤ 55) :
    extend (entry pc).window [] (List.replicate n (.bit true) ++ file rs) =
    frameNames pc (55+n) rs := by
  have len : 55+n-pc.length = (55-pc.length)+n := by omega
  simp [entry,State.window,extend,bits_pack,layout,len,file,frameNames,
    OpenTuring.RegisterMachine.DecoderFrame.UnaryLayout.frameAtLeast, OpenTuring.RegisterMachine.DecoderFrame.UnaryLayout.schema, OpenTuring.RegisterMachine.DecoderFrame.Schema.assemble, controlBits,
    OpenTuring.RegisterMachine.DecoderFrame.UnaryLayout.registers,
    List.append_assoc,List.map_map,Function.comp_def]
  rw [← List.append_assoc,List.replicate_append_replicate]

def root (s : State) : Bool := s.q == 106 && s.dir

def jumpAt (source dst : State) : Bool :=
  match advance source >>= fastSeek root 200 with
  | none => false
  | some s => decide (s = dst)

def jumpCheck (pc dst : List Char) : Bool :=
  pc.length ≤ 55 && dst.length ≤ 55 && jumpAt (entry pc) (entry dst)

theorem jump_sound {pc dst} (ok : jumpCheck pc dst = true) (rs : Registers) :
    FirstTrace (frameNames pc 55 rs) (frameNames dst 55 rs) := by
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
    have h := pack_pos (cs.map (· == '1') ++ List.replicate (55-(c::cs).length) true)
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
  r < 9 && pc.length ≤ 55 && dst.length ≤ 55 &&
    regAt m r (fastSeek boundary 200 (entry pc)) (entry dst)

/-- A decrement sends the two branches through the same inbound traversal. -/
def decCheck (r : Nat) (pc zero pos : List Char) : Bool :=
  match fastSeek boundary 200 (entry pc) with
  | none => false
  | some inbound =>
    (r < 9 && pc.length ≤ 55 && zero.length ≤ 55 && regAt .zero r (some inbound) (entry zero)) &&
    (r < 9 && pc.length ≤ 55 && pos.length ≤ 55 && regAt .pos r (some inbound) (entry pos))

theorem decCheck_eq (r : Nat) (pc zero pos : List Char) :
    decCheck r pc zero pos = (regCheck .zero r pc zero && regCheck .pos r pc pos) := by
  cases h : fastSeek boundary 200 (entry pc) <;> simp [decCheck, regCheck, h, regAt]

/-- Verification of one address comprises two traversals of the fixed binary
header. The entire operation on arbitrary unary registers is the shared core. -/
theorem reg_sound {m r pc dst} (ok : regCheck m r pc dst = true) :
    FirstTrace (frameNames pc 55 (input m r)) (frameNames dst (55+growth m) (output m r)) := by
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

end Berkeley_279.Native.Header
