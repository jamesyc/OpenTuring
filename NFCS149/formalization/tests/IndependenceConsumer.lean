module
import NFCS149.Independence
import NFCS149.IndependenceAudit

set_option warningAsError true

/-- The final negative direction requires consistency and has no separate
finite-bank proof argument. -/
example (consistent : OpenTuring.Theory.NF.withCS.Consistent) :
    ¬OpenTuring.Theory.NF.withCS.Derives
      (OpenTuring.Logic.Membership.Neg NFCS149.haltingSentence.formula) :=
  NFCS149.not_derives_nonhalting consistent

/-- The final public statement uses one fixed sentence on both sides and
keeps the arithmetic soundness assumption explicit. -/
example (sound : OpenTuring.Theory.NF.SigmaOneSound OpenTuring.Theory.NF.withCS) :
    ¬OpenTuring.Theory.NF.withCS.Derives NFCS149.haltingSentence.formula ∧
    ¬OpenTuring.Theory.NF.withCS.Derives
      (OpenTuring.Logic.Membership.Neg NFCS149.haltingSentence.formula) :=
  NFCS149.two_sided_independence sound

/-- The consistency calibration is unconditional as an equivalence. -/
example : ¬NFCS149.machine.Halts ↔ OpenTuring.Theory.NF.withCS.Consistent :=
  NFCS149.nonhalting_iff_consistent
