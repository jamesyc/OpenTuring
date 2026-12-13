module
public import OpenTuring.Logic.Membership.Deduction
public import OpenTuring.Logic.Membership.TheorySemantics
@[expose] public section

namespace OpenTuring.Logic.Membership.Theory

open OpenTuring.Logic.AxiomSet (extend adjoin)

theorem derives_base {base extra : Theory} {p : Formula} (h : base.Derives p) :
    Derives (extend base extra) p := h.mono fun _ => Or.inl

theorem derives_extra {base extra : Theory} {p : Formula} (h : extra.Derives p) :
    Derives (extend base extra) p := h.mono fun _ => Or.inr

theorem assignmentValid_extend_iff {V : Type u} (base extra : Theory) (E : V → V → Prop) :
    AssignmentValid (extend base extra) E ↔ base.AssignmentValid E ∧ extra.AssignmentValid E :=
  ⟨fun h => ⟨fun p hp => h p (.inl hp), fun p hp => h p (.inr hp)⟩,
    fun h p hp => hp.elim (h.1 p) (h.2 p)⟩

/-- Validity of an adjoined sentence, without an inhabited-carrier requirement. -/
theorem assignmentValid_adjoin_iff {V : Type u} (base : Theory) (sentence : Formula) (E : V → V → Prop) :
    AssignmentValid (adjoin base sentence) E ↔ base.AssignmentValid E ∧ ∀ env, eval E sentence env :=
  ⟨fun h => ⟨fun p hp => h p (.inl hp), h sentence (.inr rfl)⟩,
    fun h p hp => hp.elim (h.1 p) (fun same => same.symm ▸ h.2)⟩

/-- Calibrate environment-independent sentence semantics at an explicit inhabited carrier. -/
theorem valid_iff_of_eval_iff {V : Type u} {E : V → V → Prop} {sentence : Formula}
    {property : Prop} (inhabited : Nonempty V)
    (meaning : ∀ env, eval E sentence env ↔ property) :
    (∀ env, eval E sentence env) ↔ property := by
  obtain ⟨point⟩ := inhabited
  exact ⟨fun h => (meaning (fun _ => point)).mp (h _), fun h env => (meaning env).mpr h⟩

theorem assignmentValid_adjoin_iff_of_eval_iff {V : Type u} (base : Theory) (sentence : Formula)
    (E : V → V → Prop) {property : Prop} (inhabited : Nonempty V)
    (meaning : ∀ env, eval E sentence env ↔ property) :
    AssignmentValid (adjoin base sentence) E ↔ base.AssignmentValid E ∧ property :=
  (assignmentValid_adjoin_iff base sentence E).trans
    (and_congr Iff.rfl (valid_iff_of_eval_iff inhabited meaning))

end OpenTuring.Logic.Membership.Theory
