module
public import I3_276.Machine.GraphHalting
public import I3_276.Machine.Ranges.Part0
public import I3_276.Machine.Ranges.Part1
public import I3_276.Machine.Ranges.Part2
public import I3_276.Machine.Ranges.Part3
public import I3_276.Machine.Ranges.Part4
public import I3_276.Machine.Ranges.Part5
public import I3_276.Machine.Ranges.Part6
public import I3_276.Machine.Ranges.Part7
open OpenTuring.Machine.Simulation (Terminates)
@[expose] public section

open I3_276.Shared

open OpenTuring OpenTuring.Verification

namespace I3_276.VM.Decoder

private theorem siteCheck_sound {i : Nat} (h : siteCheck i = true) :
    verifySite (addr i) (decode (cmd i)) = true ∧ Valid (decode (cmd i)) := by
  cases e : cmd i <;> simp only [siteCheck,e,decode,OpenTuring.RegisterMachine.Instruction.map,id,verifySite,Valid,slotEntry_eq,
    frameNames_eq,Header.regCheck,Header.jumpCheck,OpenTuring.RegisterMachine.DecoderFrame.PackedDecoder.regCheck,
    OpenTuring.RegisterMachine.DecoderFrame.PackedDecoder.jumpCheck,RegisterCore.decoder,layout,addr,String.toList_ofList,
    String.length_ofList,addrDigits_bound,Bool.and_true,Bool.true_and,
    decide_true,Bool.and_eq_true,decide_eq_true_eq] at h ⊢
  · exact ⟨⟨decide_eq_true h.1, h.2⟩, h.1, trivial⟩
  · have hr := decide_eq_true h.1.1
    exact ⟨⟨⟨hr, h.1.2⟩,hr,h.2⟩,h.1.1,trivial⟩
  · exact ⟨h,trivial⟩
  · exact ⟨h,trivial⟩

/-- Both branches of every decoded instruction satisfy the physical checker,
and the updated register and frame width are in range. -/
theorem checked (i : Nat) (h : i < count) :
    verifySite (addr i) (decode (cmd i)) = true ∧ Valid (decode (cmd i)) := by
  have all : Interval siteCheck 0 count :=
    ((interval0.join interval1).join (interval2.join interval3)).join
      ((interval4.join interval5).join (interval6.join interval7))
  exact siteCheck_sound (all i (Nat.zero_le _) h)

theorem sound {i pc op} (h : raw i = some (pc,op)) : verifySite pc op = true ∧ Valid op := by
  unfold raw at h
  split at h
  · cases h
    exact checked _ ‹_›
  · contradiction

open OpenTuring.Machine.Packed in
theorem graph_blank_halting_iff : OpenTuring.PartialRun.Halts (OpenTuring.Machine.Packed.step machine) blank ↔ Terminates step start :=
  graph_blank_halting_iff_of checked

end I3_276.VM.Decoder
