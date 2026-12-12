module
public import ZF155.Machine.Decoder.Checks
public import Turing.Verification.VerifyInterval
import ZF155.Machine.Decoder.Sites1
import ZF155.Machine.Decoder.Sites2

@[expose] public section
namespace ZF155
open Turing.RegisterMachine.UnaryDecoder Turing.Machine.Binary.Terminal

theorem allSites : Turing.Verification.Interval siteCheck 0 2313 :=
  join_intervals [DecoderSites.first, DecoderSites.second]

theorem decoder_valid (p : PC) :
    (hardware.decoderChecks machine 169 path).checkLiveSite program live p = true := by
  simpa only [siteCheck, p.isLt, ↓reduceDIte, Fin.eta,
    Turing.RegisterMachine.DecoderChecks.checkLiveSite, program,
    Turing.RegisterMachine.Tagged.instruction_eq instruction? image_valid p] using
      allSites p.val (Nat.zero_le _) p.isLt

end ZF155
