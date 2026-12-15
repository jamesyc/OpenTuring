module
public import OpenTuring.SetTheory.Cantorian.Sentence
public import OpenTuring.Logic.Membership.Extensions

/-! Adjoining the Cantorian-sets axiom to any membership theory.
The construction does not select NF, NFU, ZF, or an arithmetic interpretation. -/
@[expose] public section

namespace OpenTuring.SetTheory.Cantorian
open OpenTuring.Logic.Membership

/-- Optional CS extension of the caller's base theory. -/
def withAxiom (base : Theory) : Theory :=
  OpenTuring.Logic.AxiomSet.adjoin base axiomSentence.formula

theorem base_included (base : Theory) {p : Formula} (h : base p) : withAxiom base p :=
  .inl h

theorem axiom_included (base : Theory) : withAxiom base axiomSentence.formula :=
  .inr rfl

theorem withAxiom_closed {base : Theory} (closed : ∀ p, base p → Closed p)
    {p : Formula} (h : withAxiom base p) : Closed p :=
  h.elim (closed p) (fun same => same.symm ▸ axiomSentence.bound)

/-- Consistency descends to the base theory; no converse is asserted. -/
theorem base_consistent {base : Theory} (consistent : Theory.Consistent (withAxiom base)) :
    Theory.Consistent base :=
  fun contradiction => consistent (contradiction.mono (fun _ => base_included base))

/-- The exact semantic extension, with an explicit inhabited carrier. -/
theorem assignmentValid_withAxiom_iff {V : Type u} (base : Theory) (E : V → V → Prop)
    (inhabited : Nonempty V) :
    Theory.AssignmentValid (withAxiom base) E ↔
      Theory.AssignmentValid base E ∧ Axiom E :=
  Theory.assignmentValid_adjoin_iff_of_eval_iff base axiomSentence.formula E inhabited
    eval_axiomSentence

end OpenTuring.SetTheory.Cantorian
