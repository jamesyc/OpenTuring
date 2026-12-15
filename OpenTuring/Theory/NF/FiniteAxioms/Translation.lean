module
public import OpenTuring.Theory.NF.FiniteAxioms.Satisfaction
public import OpenTuring.Theory.NF.FiniteAxioms.CoreTranslation

/-! The concrete membership-to-WK40 syntax translation and its exact reading
on the equality quotient. No function-congruence axiom beyond the displayed
finite clauses is required. -/
@[expose] public section
namespace OpenTuring.Theory.NF.FiniteAxioms
open FFL FFL.FirstOrder
open OpenTuring.Logic.Membership

theorem translate_valid_of_derives {A : Type u} {s : Signature A} (satisfies : Satisfies s)
    (p : OpenTuring.Logic.Membership.Sentence) (proved : withCS.Derives p.formula) :
    @Semiformula.Evalb language A 0 (structureOf s) ![] (translate p) := by
  obtain ⟨core,cs⟩ := (satisfies_iff_laws s).mp satisfies
  apply (translate_eval core p).mpr
  let model := cs.nfCSModel core
  have valid := (csModel_iff_assignmentValid.mp model).2
  have truth := Theory.provable_valid core.membership valid proved (fun _ => core.inj s.zero)
  exact (p.formula.evalScoped_iff_eval core.membership p.bound Fin.elim0
    (fun _ => core.inj s.zero) (fun i => Fin.elim0 i)).mpr truth

end OpenTuring.Theory.NF.FiniteAxioms
