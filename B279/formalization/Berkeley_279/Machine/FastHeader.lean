module
public import Berkeley_279.Machine.Header
@[expose] public section

namespace Berkeley_279.Native.Header

open Berkeley_279.Native
open OpenTuring.Machine.Tape

abbrev fastSeek := PackedHeader.fastSeek Berkeley_279.Machine.mirrorMachine
abbrev fastSeek_first := @PackedHeader.fastSeek_first _ Berkeley_279.Machine.mirrorMachine straightRows [5]
abbrev fastSeek_trace := @PackedHeader.fastSeek_trace _ Berkeley_279.Machine.mirrorMachine straightRows [5]

end Berkeley_279.Native.Header
