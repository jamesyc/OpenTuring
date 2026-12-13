module
import OpenTuring.Theory.I0.ProperUltrapower

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory OpenTuring.Theory.I0

example {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    (h : V↓[ℒₛₑₜ] ⊧ properUltrapowerSentence) : HasProperUltrapower V :=
  (models_properUltrapower_iff V).mp h
