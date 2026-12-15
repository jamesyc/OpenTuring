module
public import OpenTuring.RegisterMachine.Tape.DecoderFrame
public import OpenTuring.Machine.Tape.PackedHeader
@[expose] public section

namespace OpenTuring.RegisterMachine.DecoderFrame

open OpenTuring.Machine.Packed OpenTuring.Machine.Tape OpenTuring.Machine.Tape.PackedHeader

namespace PackedDecoder

inductive Mode | inc | zero | pos deriving DecidableEq

def input (m : Mode) (r : Nat) : Registers :=
  match m with
  | .inc => variables
  | .zero => OpenTuring.Store.set variables r []
  | .pos => OpenTuring.Store.set variables r [.bit true,.rep r]

def output (m : Mode) (r : Nat) : Registers :=
  match m with
  | .inc => OpenTuring.Store.set variables r [.bit true,.rep r]
  | .zero => OpenTuring.Store.set variables r []
  | .pos => variables

def growth : Mode → Nat | .zero => 0 | _ => 1

end PackedDecoder

/-- The table and calling convention of a packed binary header around a unary
register file. Search fuels affect only completeness of the executable check. -/
structure PackedDecoder (format : RowFormat) where
  machine : Machine format
  straightRows : List (Nat × Bool)
  carryStates : List Nat
  layout : UnaryLayout
  width : Nat
  positive : 0 < width
  startQ : PackedDecoder.Mode → Nat → Nat
  endQ : PackedDecoder.Mode → Nat
  coreFuel : Nat
  headerFuel : Nat

namespace PackedDecoder

variable {format : RowFormat} (D : PackedDecoder format)

abbrev stepConfig := symStep D.machine D.straightRows D.carryStates

def file (rs : Registers) : List Atom :=
  D.layout.schema.afterControl ++
    D.layout.registers.flatMap (fun i => D.layout.schema.beforeRegister i ++ rs i) ++
    D.layout.schema.suffix

def enter (m : Mode) (r : Nat) : WordConfig := ⟨D.startQ m r,true,[],D.file (input m r)⟩
def exit (m : Mode) (r : Nat) : WordConfig :=
  ⟨D.endQ m,false,List.replicate (growth m) (.bit true) ++ D.file (output m r),[]⟩

def checkCase (m : Mode) (r : Nat) : Bool :=
  match PartialRun.searchWithin D.stepConfig (fun s => s.front.isEmpty && !s.right) D.coreFuel (D.enter m r) with
  | none => false
  | some s => !s.right && s.front.isEmpty && samePose s (D.exit m r)

theorem apply_core {m : Mode} {r : Nat} (checked : D.checkCase m r = true) (left) :
    Trace D.stepConfig (extend (D.enter m r) left []) (extend (D.exit m r) left []) := by
  cases e : PartialRun.searchWithin D.stepConfig (fun s => s.front.isEmpty && !s.right) D.coreFuel (D.enter m r) with
  | none => simp [checkCase,e] at checked
  | some s =>
    refine .trans (searchWithin_trace symStep_extend e left []) (.same ?_)
    rcases s with ⟨q,d,back,front⟩
    cases d <;> simp [checkCase,e] at checked
    obtain ⟨rfl,ok⟩ := checked
    simpa [samePose,extend,exit] using ok

variable {α : Type} (readBit : α → Bool)

def entry (pc : List α) : PackedHeader.State :=
  ⟨D.layout.root,true,packBits D.layout.rear,
    packBits (pc.map readBit ++ List.replicate (D.width-pc.length) true)⟩

abbrev frameNames (pc : List α) (width : Nat) :=
  D.layout.frameAtLeast (pc.map readBit) width

theorem entry_frame (pc : List α) (rs : Registers) (n : Nat) (length : pc.length ≤ D.width) :
    extend (D.entry readBit pc).window [] (List.replicate n (.bit true) ++ D.file rs) =
    D.frameNames readBit pc (D.width+n) rs := by
  have len : D.width+n-pc.length = (D.width-pc.length)+n := by omega
  simp [entry,PackedHeader.State.window,extend,bits_pack,len,file,frameNames,
    UnaryLayout.frameAtLeast, UnaryLayout.schema, Schema.assemble,
    List.append_assoc,List.map_map,Function.comp_def]
  rw [← List.append_assoc,List.replicate_append_replicate]

def root (s : PackedHeader.State) : Bool := s.q == D.layout.root && s.dir
theorem entry_start (pc : List α) (rs : Registers) (h : pc.length ≤ D.width) :
    extend (D.entry readBit pc).window [] (D.file rs) = D.frameNames readBit pc D.width rs :=
  D.entry_frame readBit pc rs 0 h


def jumpAt (source dst : PackedHeader.State) : Bool :=
  match advance D.machine source >>= fastSeek D.machine D.root D.headerFuel with
  | none => false
  | some s => decide (s = dst)

def jumpCheck (pc dst : List α) : Bool :=
  pc.length ≤ D.width && dst.length ≤ D.width && D.jumpAt (D.entry readBit pc) (D.entry readBit dst)

theorem jump_sound {pc dst} (ok : D.jumpCheck readBit pc dst = true) (rs : Registers) :
    FirstTrace D.stepConfig (D.frameNames readBit pc D.width rs) (D.frameNames readBit dst D.width rs) := by
  simp only [jumpCheck,jumpAt,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨srcLen,dstLen⟩,ok⟩ := ok
  cases f : advance D.machine (D.entry readBit pc) with
  | none => simp [f] at ok
  | some first =>
    cases s : fastSeek D.machine D.root D.headerFuel first with
    | none => simp [f,s] at ok
    | some found =>
      obtain rfl : found = D.entry readBit dst := by simpa [f,s] using ok
      simpa [← D.entry_start readBit pc rs srcLen,← D.entry_start readBit dst rs dstLen] using
        (show FirstTrace D.stepConfig _ _ from ⟨_,symStep_extend (advance_sound f) [] (D.file rs),fastSeek_trace s [] (D.file rs)⟩)

def boundary (s : PackedHeader.State) : Bool := s.dir && s.front == 1

private theorem entry_not_boundary (pc : List α) : boundary (D.entry readBit pc) = false := by
  have h : pc.map readBit ++ List.replicate (D.width-pc.length) true ≠ [] := by
    have := D.positive
    intro e; have len := congrArg List.length e; simp only [List.length_append, List.length_map, List.length_replicate, List.length_nil] at len; omega
  simp only [boundary,entry,Bool.true_and,beq_eq_false_iff_ne]
  generalize pc.map readBit ++ List.replicate (D.width-pc.length) true = xs at *
  cases xs with
  | nil => contradiction
  | cons x xs =>
    have := pack_pos xs
    simp only [packBits,push]
    omega

def fromCore (m : Mode) (left : Nat) : PackedHeader.State := ⟨D.endQ m,false,1,left⟩

def regAt (m : Mode) (r : Nat) (inbound : Option PackedHeader.State) (dst : PackedHeader.State) : Bool :=
  match inbound with
  | none => false
  | some u =>
    boundary u && u.q == D.startQ m r &&
    match fastSeek D.machine D.root D.headerFuel (D.fromCore m u.rear) with
    | none => false
    | some t => decide (t = dst)

def regCheck (m : Mode) (r : Nat) (pc dst : List α) : Bool :=
  r < D.layout.count && pc.length ≤ D.width && dst.length ≤ D.width &&
    D.regAt m r (fastSeek D.machine boundary D.headerFuel (D.entry readBit pc)) (D.entry readBit dst)

/-- A decrement sends the two branches through the same inbound traversal. -/
def decCheck (r : Nat) (pc zero pos : List α) : Bool :=
  match fastSeek D.machine boundary D.headerFuel (D.entry readBit pc) with
  | none => false
  | some inbound =>
    (r < D.layout.count && pc.length ≤ D.width && zero.length ≤ D.width && D.regAt .zero r (some inbound) (D.entry readBit zero)) &&
    (r < D.layout.count && pc.length ≤ D.width && pos.length ≤ D.width && D.regAt .pos r (some inbound) (D.entry readBit pos))

theorem decCheck_eq (r : Nat) (pc zero pos : List α) :
    D.decCheck readBit r pc zero pos = (D.regCheck readBit .zero r pc zero && D.regCheck readBit .pos r pc pos) := by
  cases h : fastSeek D.machine boundary D.headerFuel (D.entry readBit pc) <;> simp [decCheck, regCheck, h, regAt]

/-- Verification of one address comprises two traversals of the fixed binary
header. The entire operation on arbitrary unary registers is the shared core. -/
theorem reg_sound (all_cases : ∀ (m : Mode) (r : Fin D.layout.count), D.checkCase m r = true)
    {m r pc dst} (ok : D.regCheck readBit m r pc dst = true) :
    FirstTrace D.stepConfig (D.frameNames readBit pc D.width (input m r)) (D.frameNames readBit dst (D.width+growth m) (output m r)) := by
  simp only [regCheck,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨hr,sl⟩,dl⟩,ok⟩ := ok
  cases en : fastSeek D.machine boundary D.headerFuel (D.entry readBit pc) with
  | none => simp [regAt,en] at ok
  | some u =>
    cases ex : fastSeek D.machine D.root D.headerFuel (D.fromCore m u.rear) with
    | none => simp [regAt,en,ex] at ok
    | some t =>
      simp only [regAt,en,ex,boundary,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
      obtain ⟨⟨⟨hd,hf⟩,hq⟩,rfl⟩ := ok
      have pre := @fastSeek_first _ D.machine D.straightRows D.carryStates _ _ _ _ (D.entry_not_boundary readBit pc) en [] (D.file (input m r))
      have core := D.apply_core (all_cases m ⟨r,hr⟩) (bits u.rear)
      have post := @fastSeek_trace _ D.machine D.straightRows D.carryStates _ _ _ _ ex [] (List.replicate (growth m) (.bit true) ++ D.file (output m r))
      rw [← D.entry_start readBit pc (input m r) sl,← D.entry_frame readBit dst (output m r) _ dl]
      have empty : bits 1 = [] := bits_pack []
      simpa [PackedHeader.State.window,hd,hq,hf,extend,fromCore,enter,exit,empty] using
        pre.trans (by
          simpa only [PackedHeader.State.window,hd,hq,hf,extend,fromCore,enter,exit,empty,List.nil_append,List.append_nil,
            Bool.false_eq_true,ite_true,ite_false] using core.trans (by
              simpa [PackedHeader.State.window,fromCore,extend,exit,empty] using post))

end PackedDecoder
end OpenTuring.RegisterMachine.DecoderFrame
