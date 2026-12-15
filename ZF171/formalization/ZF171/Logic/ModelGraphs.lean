module

public import OpenTuring.SetTheory.Membership.DefinableHistory
public import OpenTuring.Theory.ZF.Adapters.Membership
public import ZF171.Logic.History

open OpenTuring.Logic.Membership

@[expose] public section
namespace ZF171.Logic.ModelGraphs
open OpenTuring.Theory.ZF OpenTuring.SetTheory.Membership OpenTuring.SetTheory.Arithmetic

variable {V : Type u} {E : V → V → Prop}

/-- Three definable coordinate functions on an internal initial segment
suffice for our set-coded halting predicate. No external well-foundedness,
choice of a standard time, or standardness of the model is required. -/
theorem internalHalts_of_definable_run (M : Model E) {k dom z : V} {q l r : V → V}
    (hk : NatObject E k) (hd : Succ E k dom) (hz : OpenTuring.SetTheory.Arithmetic.Empty E z)
    (member0 : E z dom)
    (hq : DefinableOn E dom q) (hl : DefinableOn E dom l) (hr : DefinableOn E dom r)
    (hq0 : q z = z) (hl0 : l z = z) (hr0 : r z = z)
    (step : ∀ i, E i k → ∃ j, Succ E i j ∧ E j dom ∧
      RunSemantics.InternalStep E (q i) (l i) (r i) (q j) (l j) (r j))
    (last : Numeral E 120 (q k) ∧ ∃ t, BitCons E false t (r k)) :
    RunSemantics.InternalHalts E := by
  obtain ⟨hqk, t, hrk⟩ := last
  exact history_of_definable_run
    (OpenTuring.Logic.FirstOrder.ZFModel.extensional M (fun _ => z))
    (OpenTuring.Logic.FirstOrder.ZFModel.pairing M (fun _ => z))
    (OpenTuring.Logic.FirstOrder.ZFModel.pureSchemas M).replacement hk hd hz member0 hq hl hr
    ⟨hq0, hl0, hr0⟩ step
    ⟨t, hqk, hrk⟩

end ZF171.Logic.ModelGraphs
