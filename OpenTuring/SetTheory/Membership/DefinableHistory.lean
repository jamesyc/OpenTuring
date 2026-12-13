module
public import OpenTuring.SetTheory.Membership.DefinableGraphs
public import OpenTuring.SetTheory.BinaryHistory

/-! Model-internal histories assembled from definable coordinate functions. -/
@[expose] public section
namespace OpenTuring.SetTheory.Membership

open OpenTuring.Logic.FirstOrder OpenTuring.SetTheory.Arithmetic

variable {V : Type u} {E : V → V → Prop}

/-- Three definable coordinate functions yield a history in the model,
with any stated initial and terminal observations. -/
theorem history_of_definable_run (extensional : Internal.Extensional E) (pairs : Pairing E)
    (replacement : Replacement E (PureBinary E)) {k dom z : V} {q l r : V → V}
    {step : OpenTuring.Logic.FirstOrder.Internal.Configuration V →
      OpenTuring.Logic.FirstOrder.Internal.Configuration V → Prop}
    {initial : V → OpenTuring.Logic.FirstOrder.Internal.Configuration V → Prop}
    {terminal : OpenTuring.Logic.FirstOrder.Internal.Configuration V → Prop}
    (hk : NatObject E k) (hd : Succ E k dom) (hz : OpenTuring.SetTheory.Arithmetic.Empty E z)
    (member0 : E z dom)
    (hq : DefinableOn E dom q) (hl : DefinableOn E dom l) (hr : DefinableOn E dom r)
    (first : initial z ⟨q z, l z, r z⟩)
    (steps : ∀ i, E i k → ∃ j, Succ E i j ∧ E j dom ∧ step ⟨q i, l i, r i⟩ ⟨q j, l j, r j⟩)
    (last : terminal ⟨q k, l k, r k⟩) :
    HaltingHistory E step initial terminal := by
  obtain ⟨qs, qFun, qAt⟩ := collect_values extensional pairs replacement hq
  obtain ⟨ls, lFun, lAt⟩ := collect_values extensional pairs replacement hl
  obtain ⟨rs, rFun, rAt⟩ := collect_values extensional pairs replacement hr
  have kmem := (hd k).mpr (Or.inr rfl)
  refine ⟨k, dom, z, qs, ls, rs, hk, hd, hz, qFun, lFun, rFun,
    ⟨_, _, _, qAt z member0, lAt z member0, rAt z member0, first⟩, ?_,
    ⟨_, _, _, qAt k kmem, lAt k kmem, rAt k kmem, last⟩⟩
  intro i hi
  obtain ⟨j, hj, hjd, edge⟩ := steps i hi
  have hid := (hd i).mpr (Or.inl hi)
  exact ⟨j, hj, _, _, _, _, _, _, qAt i hid, lAt i hid, rAt i hid, qAt j hjd, lAt j hjd, rAt j hjd, edge⟩

end OpenTuring.SetTheory.Membership
