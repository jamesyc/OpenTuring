module
public import Berkeley_279.Machine.LocalTrace
public import OpenTuring.Machine.Tape.PackedHeader
@[expose] public section

namespace Berkeley_279.Native.Header

open Berkeley_279.Native
open OpenTuring.Machine.Tape

export PackedHeader (State State.window push bits packBits pack_pos bits_pack)

abbrev advance := PackedHeader.advance Berkeley_279.Machine.mirrorMachine
abbrev advance_sound := @PackedHeader.advance_sound _ Berkeley_279.Machine.mirrorMachine straightRows [5]

end Berkeley_279.Native.Header
