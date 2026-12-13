module
public import Berkeley_279.Machine.Ranges.Block28
public import Berkeley_279.Machine.Ranges.Block29
public import Berkeley_279.Machine.Ranges.Block30
public import Berkeley_279.Machine.Ranges.Block31
public section

namespace Berkeley_279.Native.Decoder

/-- The partition is consecutive and covers every decoder site. -/
theorem all_decoder_sites : OpenTuring.Verification.Interval siteCheck 0 7332 :=
  join_intervals [
    decoderBlock00, decoderBlock01, decoderBlock02, decoderBlock03,
    decoderBlock04, decoderBlock05, decoderBlock06, decoderBlock07,
    decoderBlock08, decoderBlock09, decoderBlock10, decoderBlock11,
    decoderBlock12, decoderBlock13, decoderBlock14, decoderBlock15,
    decoderBlock16, decoderBlock17, decoderBlock18, decoderBlock19,
    decoderBlock20, decoderBlock21, decoderBlock22, decoderBlock23,
    decoderBlock24, decoderBlock25, decoderBlock26, decoderBlock27,
    decoderBlock28, decoderBlock29, decoderBlock30, decoderBlock31]

/-- Every concrete instruction, including each zero and positive decrement
branch, has its symbolic physical execution certificate. -/
theorem every_site (i : Nat) (bound : i < count) :
    verifySite (addr i) (decode (cmd i)) = true ∧ Valid (decode (cmd i)) :=
  siteCheck_sound (all_decoder_sites i (Nat.zero_le _) bound)

end Berkeley_279.Native.Decoder
