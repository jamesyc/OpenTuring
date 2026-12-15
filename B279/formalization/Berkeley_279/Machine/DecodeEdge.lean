/- Adapted from I3-276 at OpenTuring commit ef71a41a8fa406b5a0379bd6edfa68f98d7cc468.
   Original project license and notices are preserved in the package. -/
module
public import Berkeley_279.Machine.FastHeader
public import Berkeley_279.Machine.RegisterCore
@[expose] public section

namespace Berkeley_279.Native.Header
open RegisterCore

abbrev jumpCheck := decoder.jumpCheck (fun c : Char => c == '1')
abbrev regCheck := decoder.regCheck (fun c : Char => c == '1')
abbrev decCheck := decoder.decCheck (fun c : Char => c == '1')

theorem decCheck_eq (r : Nat) (pc zero pos : List Char) :
    decCheck r pc zero pos = (regCheck .zero r pc zero && regCheck .pos r pc pos) :=
  decoder.decCheck_eq _ r pc zero pos

theorem jump_sound {pc dst} (ok : jumpCheck pc dst = true) (rs : Registers) :
    FirstTrace (frameNames pc 55 rs) (frameNames dst 55 rs) :=
  decoder.jump_sound _ ok rs

theorem reg_sound {m r pc dst} (ok : regCheck m r pc dst = true) :
    FirstTrace (frameNames pc 55 (input m r)) (frameNames dst (55+growth m) (output m r)) :=
  decoder.reg_sound _ all_cases ok

end Berkeley_279.Native.Header
