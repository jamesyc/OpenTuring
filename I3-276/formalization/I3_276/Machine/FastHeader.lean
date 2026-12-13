module
public import I3_276.Machine.Header
@[expose] public section

namespace I3_276.VM.Header

open I3_276.VM
open OpenTuring.Machine.Tape

abbrev fastSeek := PackedHeader.fastSeek I3_276.Shared.machine
abbrev fastSeek_first := @PackedHeader.fastSeek_first _ I3_276.Shared.machine straightRows [76]
abbrev fastSeek_trace := @PackedHeader.fastSeek_trace _ I3_276.Shared.machine straightRows [76]

end I3_276.VM.Header
