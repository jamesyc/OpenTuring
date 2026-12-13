module
public import OpenTuring.Logic.Membership.ScopedFormula
public import OpenTuring.Logic.Membership.TheorySemantics

/-! Closed theories have finite-assignment semantics, including on empty carriers.
The bridge to the total-assignment deduction interface requires a nonempty carrier. -/
@[expose] public section

namespace OpenTuring.Logic.Membership

/-- An axiom predicate whose members carry a proof that they are closed. -/
abbrev SentenceTheory := AxiomSet Sentence

namespace SentenceTheory

/-- Satisfaction of closed axioms, evaluated with the unique empty assignment. -/
def Models {V : Type u} (T : SentenceTheory) (E : V → V → Prop) : Prop :=
  ∀ p, T p → p.eval E Fin.elim0

/-- Forget the scope witnesses when passing axioms to natural deduction. -/
def toTheory (T : SentenceTheory) : Theory :=
  AxiomSet.map ScopedFormula.formula T

/-- A structure satisfying closed axioms; the carrier is allowed to be empty. -/
structure SentenceStructure (T : SentenceTheory) where
  Carrier : Type u
  mem : Carrier → Carrier → Prop
  satisfies : T.Models mem

theorem models_toTheory {V : Type u} {T : SentenceTheory} {E : V → V → Prop}
    (model : T.Models E) : T.toTheory.AssignmentValid E := by
  rintro _ ⟨p, member, rfl⟩ env
  exact (p.eval_iff_eval E Fin.elim0 env (fun i => Fin.elim0 i)).mp (model p member)

/-- On a nonempty carrier, the sentence and total-assignment readings agree. -/
theorem models_iff_toTheory {V : Type u} (T : SentenceTheory) (E : V → V → Prop)
    (inhabited : Nonempty V) : T.Models E ↔ T.toTheory.AssignmentValid E := by
  constructor
  · exact models_toTheory
  · intro model p member
    obtain ⟨point⟩ := inhabited
    exact (p.eval_iff_eval E Fin.elim0 (fun _ => point) (fun i => Fin.elim0 i)).mpr
      (model p.formula ⟨p, member, rfl⟩ (fun _ => point))

theorem models_extend {V : Type u} (base extra : SentenceTheory) (E : V → V → Prop) :
    Models (AxiomSet.extend base extra) E ↔ base.Models E ∧ extra.Models E :=
  ⟨fun model => ⟨fun p h => model p (.inl h), fun p h => model p (.inr h)⟩,
    fun model p h => h.elim (model.1 p) (model.2 p)⟩

theorem models_adjoin {V : Type u} (base : SentenceTheory) (p : Sentence) (E : V → V → Prop) :
    Models (AxiomSet.adjoin base p) E ↔ base.Models E ∧ p.eval E Fin.elim0 :=
  AxiomSet.forall_adjoin_iff base p (fun q => q.eval E Fin.elim0)

/-- The existing natural-deduction system has nonempty-domain soundness. -/
theorem consistent_of_model {V : Type u} (T : SentenceTheory) (E : V → V → Prop)
    (inhabited : Nonempty V) (model : T.Models E) : T.toTheory.Consistent :=
  T.toTheory.consistent_of_model E inhabited (models_toTheory model)

end SentenceTheory
end OpenTuring.Logic.Membership
