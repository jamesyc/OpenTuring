module
import OpenTuring.Theory.ZF.Adapters.Construction
import OpenTuring.Theory.ZF.Adapters.ExpandedMembership
import OpenTuring.Theory.ZF.Adapters.FoundationContext
import OpenTuring.Theory.ZF.Adapters.FoundationOmega

/-! The named ZF adapters support the pure and expanded schema operations without
loading the ZFC or fixed NFU interpretation. -/
set_option warningAsError true in
assert_not_imported OpenTuring.SetTheory.Membership.ZFC OpenTuring.Theory.NFU.FixedZF

open OpenTuring.Logic.FirstOrder
open OpenTuring.SetTheory.Membership
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

example {V : Type} {E : V → V → Prop} (h : ZFModel E) (inhabited : Nonempty V) :
    (h.context inhabited).mem = E :=
  h.context_mem inhabited

example {V : Type} {E : V → V → Prop} (h : ZFModel E) :
    Schemas E (OpenTuring.SetTheory.Membership.PureBinary E) :=
  h.pureSchemas

#check ZFModel.schemas
#check zf_model_of_capabilities
#check OpenTuring.SetTheory.zfContext_mem
#check OpenTuring.OmegaInterpretation.foundationOmega_eval
