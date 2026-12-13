module
public import OpenTuring.Logic.Completeness
public import OpenTuring.Logic.Membership.Extensions

/-! Model existence and consistency transport for arbitrary closed membership theories. -/
@[expose] public section
namespace OpenTuring.Logic.Membership.Theory

open OpenTuring.Logic.FirstOrder
open OpenTuring.Logic.AxiomSet (adjoin)

/-- A consistent closed extension has a countable inhabited relation model. -/
theorem model_of_adjoin_consistency (base : Theory)
    (closedBase : ∀ p, base p → Closed p) (equality : EqualityDerivations base)
    {sentence : Formula} (closed : Closed sentence)
    (consistent : Consistent (adjoin base sentence)) :
    ∃ (V : Type) (mem : V → V → Prop), Nonempty (Expanded.Listing V) ∧
      base.AssignmentValid mem ∧ ∀ env, eval mem sentence env := by
  obtain ⟨V, mem, listing, model⟩ :=
    countable_model_of_consistency (adjoin base sentence) consistent
      (fun p hp => hp.elim (closedBase p) (fun same => same.symm ▸ closed))
      (equality.mono (fun _ => Or.inl))
  exact ⟨V, mem, listing, (assignmentValid_adjoin_iff base sentence mem).mp model⟩

/-- Semantic implication over all inhabited base models transports extension consistency. -/
theorem consistent_adjoin_of_model_imp (base : Theory)
    (closedBase : ∀ p, base p → Closed p) (equality : EqualityDerivations base)
    {source target : Formula} (closed : Closed source)
    (implies : ∀ {V : Type} (mem : V → V → Prop), Nonempty V → base.AssignmentValid mem →
      ∀ env, eval mem source env → eval mem target env)
    (consistent : Consistent (adjoin base source)) : Consistent (adjoin base target) := by
  obtain ⟨V, mem, ⟨listing⟩, model, sourceValid⟩ :=
    model_of_adjoin_consistency base closedBase equality closed consistent
  have inhabited : Nonempty V := ⟨listing.get 0⟩
  apply consistent_of_model mem (adjoin base target) inhabited
  exact (assignmentValid_adjoin_iff base target mem).mpr
    ⟨model, fun env => implies mem inhabited model env (sourceValid env)⟩

/-- Semantically equivalent closed sentences give equiconsistent extensions. -/
theorem consistent_adjoin_iff_of_eval_iff (base : Theory)
    (closedBase : ∀ p, base p → Closed p) (equality : EqualityDerivations base)
    {p q : Formula} (hp : Closed p) (hq : Closed q)
    (same : ∀ {V : Type} (mem : V → V → Prop), Nonempty V → base.AssignmentValid mem →
      ∀ env, eval mem p env ↔ eval mem q env) :
    Consistent (adjoin base p) ↔ Consistent (adjoin base q) :=
  ⟨consistent_adjoin_of_model_imp base closedBase equality hp
      (fun mem inh model env => (same mem inh model env).mp),
    consistent_adjoin_of_model_imp base closedBase equality hq
      (fun mem inh model env => (same mem inh model env).mpr)⟩

end OpenTuring.Logic.Membership.Theory
