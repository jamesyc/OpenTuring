module
public import OpenTuring.Theory.I0.Extension
public import Foundation.FirstOrder.SetTheory.ZF.Basic

/-! The explicit ZFC preset for the proper-ultrapower I₀ formulation. -/
@[expose] public section

namespace OpenTuring.Theory.I0

open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.SetTheory

def zfcI0 : SetTheory := OpenTuring.Theory.I0.Foundation.withI0 𝗭𝗙𝗖

instance : 𝗭𝗙 ⪯ zfcI0 := Entailment.WeakerThan.ofSubset fun _ h => .inl (.inl h)

instance : 𝗘𝗤 ℒₛₑₜ ⪯ zfcI0 := WeakerThan.trans (inferInstance : 𝗘𝗤 ℒₛₑₜ ⪯ 𝗭𝗙) inferInstance

end OpenTuring.Theory.I0
