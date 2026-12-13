module
import OpenTuring.Theory.I3.ChoiceSetup

open OpenTuring.Logic.Membership

open OpenTuring.Logic.FirstOrder
open OpenTuring.Theory.I3

example {V : Type} {E : V → V → Prop} (listed : OpenTuring.Logic.FirstOrder.Expanded.Listing V) (model : ZFCI3Model E) :
    ∃ G, Nonempty (ChoiceSetup E G) :=
  choiceSetup_of_countable_model listed model
