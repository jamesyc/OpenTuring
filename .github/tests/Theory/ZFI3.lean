module
import OpenTuring.Theory.I3.ZF

open OpenTuring.Logic.Membership
open OpenTuring.Theory.ZF

set_option warningAsError true in
assert_not_imported OpenTuring.Theory.I3.ZFC OpenTuring.Theory.I3.NamedModels OpenTuring.Theory.I3.Model
  OpenTuring.SetTheory.Axioms.Semantics OpenTuring.SetTheory.Square.FromClassModel

open OpenTuring.Logic.Membership
open OpenTuring.Theory.I3

example (p : Formula) : ZFI3Axiom p = (OpenTuring.Theory.ZF.Axiom p ∨ p = i3Axiom) := rfl

example : OpenTuring.Theory.I3.ZFI3Axiom = ZFI3Axiom := rfl

example {V : Type} (E : V → V → Prop) :
    ZFI3Model E ↔ OpenTuring.Theory.ZF.Model E ∧ (∀ env, eval E i3Axiom env) := by
  rw [show ZFI3Model E = (OpenTuring.Theory.I3.Membership.withI3 OpenTuring.Theory.ZF.Axiom).AssignmentValid E from rfl,
    OpenTuring.Theory.I3.Membership.withI3, OpenTuring.Logic.AxiomSet.adjoin, Theory.assignmentValid_extend_iff]
  exact and_congr_right fun _ =>
    ⟨fun h => h i3Axiom rfl, fun h _ hp => hp ▸ h⟩
