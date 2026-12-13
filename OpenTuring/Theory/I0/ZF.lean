module
public import OpenTuring.Theory.I0.Extension
public import Foundation.FirstOrder.SetTheory.ZF.Basic

/-! The explicit ZF preset for the proper-ultrapower I₀ formulation. -/
@[expose] public section

namespace OpenTuring.Theory.I0

open FFL.FirstOrder FFL.FirstOrder.SetTheory

def zfI0 : SetTheory := OpenTuring.Theory.I0.Foundation.withI0 𝗭𝗙

end OpenTuring.Theory.I0
