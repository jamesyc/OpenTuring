module
public import Berkeley_279.Machine.Decoder
public import OpenTuring.Verification.VerifyInterval

open Lean Elab Command in
/-- Certify one block of the physical decoder with bounded kernel reductions. -/
elab "verify_decoder_interval " name:ident low:num high:num chunk:num : command => do
  let name := mkIdentFrom name (`Berkeley_279.Native.Decoder ++ name.getId)
  elabCommand (← `(set_option maxRecDepth 16384 in
    set_option maxHeartbeats 0 in
    verify_interval $name $low $high $chunk using Berkeley_279.Native.Decoder.siteCheck))
