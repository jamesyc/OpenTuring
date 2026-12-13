module
public import I3_276.Machine.DecoderCheck
public import OpenTuring.Verification.VerifyInterval
@[expose] public section

namespace I3_276.VM.Decoder
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
verify_interval interval5 6956 8347 16 using siteCheck
end I3_276.VM.Decoder
