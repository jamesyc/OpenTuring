module
import OpenTuring.Theory.I3.NamedModels

open OpenTuring.Logic.Membership

set_option warningAsError true in
assert_not_imported OpenTuring.Theory.I0.ZF OpenTuring.Theory.I0.ZFC OpenTuring.SetTheory.Square.FromClassModel

open OpenTuring.Logic.FirstOrder OpenTuring.Theory.I3

example {V : Type} {E : V → V → Prop} (inhabited : Nonempty V)
    (ordinary : OpenTuring.Theory.ZF.Model E) (embedding : Internal.HasI3 E) : ZFI3Model E :=
  (Membership.models_withI3_iff OpenTuring.Theory.ZF.Axiom inhabited).mpr ⟨ordinary, embedding⟩

example {V : Type} {E : V → V → Prop} (h : ZFCI3Model E) : ZFI3Model E :=
  h.toZFI3

open OpenTuring.Logic.Membership in
example (futureAxioms : Theory) {V : Type} (E : V → V → Prop) :
    Theory.AssignmentValid (OpenTuring.Logic.AxiomSet.extend ZFI3Axiom futureAxioms) E ↔ ZFI3Model E ∧ futureAxioms.AssignmentValid E :=
  Theory.assignmentValid_extend_iff _ _ E
