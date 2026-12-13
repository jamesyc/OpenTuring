module
import OpenTuring.Theory.I0.Pointed

set_option warningAsError true in
assert_not_imported OpenTuring.SetTheory.Choice.DependentChoice

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Choice OpenTuring.Theory.I0

example {V : Type} [SetStructure V] [Nonempty V] :
    V↓[ℒₛₑₜ] ⊧* zfPointedDCI0 ↔
      ∃ zf : V↓[ℒₛₑₜ] ⊧* 𝗭𝗙, letI := zf; PointedDC V ∧ V↓[ℒₛₑₜ] ⊧ properUltrapowerSentence :=
  models_zfPointedDCI0_iff
