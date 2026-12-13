module
public import ZF159.Machine.Decoder.Checks
public import Turing.Verification.VerifyInterval
import ZF159.Machine.Decoder.Sites1
import ZF159.Machine.Decoder.Sites2

@[expose] public section
namespace ZF159
open Turing.RegisterMachine.UnaryDecoder Turing.Machine.Binary.Terminal

theorem allSites : Turing.Verification.Interval siteCheck 0 2283 :=
  join_intervals [DecoderSites.first, DecoderSites.second]

theorem decoder_valid (p : PC) :
    (hardware.decoderChecks machine 169 path).checkLiveSite program live p = true :=
  (hardware.decoderChecks machine 169 path).checkLiveSite_of_image
    instruction? live image_valid allSites p

end ZF159
