module
import OpenTuring.Theory.I0.ZF
import OpenTuring.Theory.I0.ZFC

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory OpenTuring.Theory.I0

example : properUltrapowerSentence ∈ zfcI0 := .inr rfl
example : 𝗭𝗙 ⪯ zfcI0 := inferInstance

example (sentence : SetTheorySentence) (member : sentence ∈ 𝗭𝗙) :
    sentence ∈ zfI0 := .inl member

example : properUltrapowerSentence ∈ zfI0 := .inr rfl

example {V : Type*} [SetStructure V] [Nonempty V]
    (base : V↓[ℒₛₑₜ] ⊧* 𝗭𝗙) (embedding : V↓[ℒₛₑₜ] ⊧ properUltrapowerSentence) :
    V↓[ℒₛₑₜ] ⊧* zfI0 :=
  (OpenTuring.Theory.I0.Foundation.models_withI0_iff 𝗭𝗙).mpr ⟨base, embedding⟩
