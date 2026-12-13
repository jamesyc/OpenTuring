module
public import I3_276.Machine.SymbolicReplay
@[expose] public section

namespace I3_276.VM

open OpenTuring.Machine.Tape

export OpenTuring.Machine.Tape (extend)
abbrev symStep_extend := @OpenTuring.Machine.Tape.symStep_extend _ I3_276.Shared.machine straightRows [76]
abbrev searchLocal := OpenTuring.PartialRun.searchWithin symStep

theorem searchLocal_trace {stop n c out} (h : searchLocal stop n c = some out) (l r) :
    Trace (extend c l r) (extend out l r) :=
  OpenTuring.Machine.Tape.searchWithin_trace symStep_extend h l r

end I3_276.VM
