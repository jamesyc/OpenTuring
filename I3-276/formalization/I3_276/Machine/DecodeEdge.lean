module
public import I3_276.Machine.FastHeader
public import I3_276.Machine.RegisterCore
@[expose] public section

namespace I3_276.VM.Header
open RegisterCore

abbrev jumpCheck := decoder.jumpCheck (fun c : Char => c == '1')
abbrev regCheck := decoder.regCheck (fun c : Char => c == '1')
abbrev entry := decoder.entry (fun c : Char => c == '1')
abbrev jumpAt := decoder.jumpAt
abbrev regAt := decoder.regAt
export OpenTuring.RegisterMachine.DecoderFrame.PackedDecoder (boundary)

theorem jump_sound {pc dst} (ok : jumpCheck pc dst = true) (rs : Registers) :
    FirstTrace (frameNames pc 64 rs) (frameNames dst 64 rs) :=
  decoder.jump_sound _ ok rs

theorem reg_sound {m r pc dst} (ok : regCheck m r pc dst = true) :
    FirstTrace (frameNames pc 64 (input m r)) (frameNames dst (64+growth m) (output m r)) :=
  decoder.reg_sound _ all_cases ok

end I3_276.VM.Header
