module
import NFCS149.IndependenceReduction
import NFCS149.IndependenceReductionAudit

set_option warningAsError true

open FFL FFL.FirstOrder
open OpenTuring.Theory.NFU.Foundation

/-- The source theorem stays visible in the reusable reduction contract. -/
example (bank : withInfinityCS ⊢ FiniteSatisfaction.bankSentence)
    (consistent : OpenTuring.Theory.NF.withCS.Consistent) :
    ¬OpenTuring.Theory.NF.withCS.Derives
      (OpenTuring.Logic.Membership.Neg NFCS149.haltingSentence.formula) :=
  NFCS149.IndependenceReduction.not_derives_nonhalting_of_bank bank consistent

