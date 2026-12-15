module
public import NFCS149.RegisterProgram
public import OpenTuring.RegisterMachine.CantorStack

@[expose] public section
namespace NFCS149.RegisterBank
export OpenTuring.RegisterMachine.CantorStack
  (bank register_cases set_O set_T set_R set_B set_C set_L set_S set_W)
end NFCS149.RegisterBank
