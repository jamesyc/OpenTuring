module
public import OpenTuring.Theory.NF.Cantorian
public import OpenTuring.SetTheory.Cantorian.Extension

/-! Optional composition of pure NF with the full Cantorian-sets axiom.
Pure NF clients can import Axioms or Semantics without this module. All
Cantorian definitions and the base-independent extension construction live
in the separate SetTheory.Cantorian component. -/
@[expose] public section

namespace OpenTuring.Theory.NF
open OpenTuring.Logic.Membership
open OpenTuring.SetTheory

/-- Pure NF with the separately defined full CS sentence adjoined. -/
def withCS : Theory := Cantorian.withAxiom Axiom

theorem withCS_closed {p : Formula} (h : withCS p) : Closed p :=
  Cantorian.withAxiom_closed (fun _ => axiom_closed) h

theorem nf_included {p : Formula} (h : Axiom p) : withCS p :=
  Cantorian.base_included Axiom h

theorem withCS_equalityDerivations : Theory.EqualityDerivations withCS :=
  equalityDerivations.mono (fun _ => nf_included)

theorem nf_consistent_of_withCS (h : Theory.Consistent withCS) : Consistent :=
  Cantorian.base_consistent h

variable {V : Type u} {E : V → V → Prop}

/-- A pure NF model plus the independent CS property, with no hidden extra schema. -/
structure CSModel (E : V → V → Prop) : Prop extends SetModel E where
  cantorianSets : Cantorian.Axiom E

theorem csModel_iff_assignmentValid : CSModel E ↔
    Nonempty V ∧ Theory.AssignmentValid withCS E := by
  constructor
  · intro model
    exact ⟨model.nonempty,
      (Cantorian.assignmentValid_withAxiom_iff Axiom E model.nonempty).mpr
        ⟨model.toSetModel.assignmentValid, model.cantorianSets⟩⟩
  · rintro ⟨inhabited, valid⟩
    have both := (Cantorian.assignmentValid_withAxiom_iff Axiom E inhabited).mp valid
    exact ⟨SetModel.of_assignmentValid inhabited both.1, both.2⟩

theorem CSModel.consistent (model : CSModel E) : Theory.Consistent withCS :=
  Theory.consistent_of_model E withCS model.nonempty
    (csModel_iff_assignmentValid.mp model).2

theorem CSModel.cantorian_iff_stronglyCantorian (model : CSModel E) (a : V) :
    Cantorian.IsCantorian E a ↔ Cantorian.IsStronglyCantorian E a :=
  ⟨model.cantorianSets a, model.toSetModel.stronglyCantorian_implies_cantorian⟩

end OpenTuring.Theory.NF
