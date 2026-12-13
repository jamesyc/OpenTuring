module
public import ZF155.Machine.Decoder.Checks
public import OpenTuring.Verification.VerifyInterval
import ZF155.Machine.Decoder.Sites1
import ZF155.Machine.Decoder.Sites2

@[expose] public section
namespace ZF155
open OpenTuring.RegisterMachine.UnaryDecoder OpenTuring.Machine.Binary.Terminal

theorem allSites : OpenTuring.Verification.Interval siteCheck 0 2313 :=
  join_intervals [DecoderSites.first, DecoderSites.second]

theorem decoder_valid (p : PC) :
    (hardware.decoderChecks machine 169 path).checkLiveSite program live p = true :=
  (hardware.decoderChecks machine 169 path).checkLiveSite_of_image
    instruction? live image_valid allSites p

end ZF155
