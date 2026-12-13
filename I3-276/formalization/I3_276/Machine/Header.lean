module
public import I3_276.Machine.LocalTrace
public import OpenTuring.Machine.Tape.PackedHeader
@[expose] public section

namespace I3_276.VM.Header

open I3_276.VM
open OpenTuring.Machine.Tape

export PackedHeader (State State.window push bits packBits pack_pos bits_pack)

abbrev advance := PackedHeader.advance I3_276.Shared.machine
abbrev advance_sound := @PackedHeader.advance_sound _ I3_276.Shared.machine straightRows [76]

end I3_276.VM.Header
