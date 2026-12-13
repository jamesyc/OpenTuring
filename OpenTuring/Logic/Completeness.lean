module
public import OpenTuring.Logic.HenkinModel

open OpenTuring.Logic.Membership

@[expose] public section

namespace OpenTuring.Logic.Membership.Theory

open OpenTuring.Logic.AxiomSet (adjoin)

/-- A closed sentence valid in every relation model of a theory is derivable
from its axioms when they are closed and derive the equality laws. -/
theorem complete (T : Theory) (closedAxioms : ∀ q, T q → Closed q)
    (equality : EqualityDerivations T) {p : Formula} (closed : Closed p)
    (valid : ∀ (V : Type) (E : V → V → Prop), Nonempty V → (∀ q, T q → ∀ env, eval E q env) →
      ∀ env : Nat → V, eval E p env) : T.Derives p := by
  classical
  by_cases consistent : T.Consistent
  · apply Classical.byContradiction
    intro missing
    let extension : Theory := adjoin T (Neg p)
    have consistentExt : extension.Consistent :=
      Theory.consistent_adjoin_iff_not_derives_neg.mpr (fun hn => missing hn.neg_elim)
    have closedExt : ∀ p, extension p → Closed p := fun q h =>
      h.elim (closedAxioms q) (fun eq => eq.symm ▸ And.intro closed trivial)
    have eqExt : Theory.EqualityDerivations extension := equality.mono (fun _ => Or.inl)
    obtain ⟨V,E,⟨listing⟩,model⟩ := countable_model_of_consistency extension consistentExt closedExt eqExt
    let env : Nat → V := fun _ => listing.get 0
    exact model (Neg p) (Or.inr rfl) env
      (valid V E ⟨env 0⟩ (fun q ax => model q (Or.inl ax)) env)
  · exact (Classical.byContradiction (fun hn => consistent hn) : Theory.Derives T .bot).explode

end OpenTuring.Logic.Membership.Theory
