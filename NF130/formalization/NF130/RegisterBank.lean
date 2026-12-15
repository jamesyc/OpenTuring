module
public import NF130.RegisterProgram
public import OpenTuring.RegisterMachine.CantorStack

@[expose] public section
namespace NF130.RegisterBank
export OpenTuring.RegisterMachine.CantorStack
  (bank register_cases set_O set_T set_R set_B set_C set_L set_S set_W)
end NF130.RegisterBank
