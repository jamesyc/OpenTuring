module
import OpenTuring.Logic.Membership.SentenceTheory

open OpenTuring.Logic OpenTuring.Logic.Membership

-- Falsity is false even when no total assignment exists.
example (E : Empty → Empty → Prop) :
    ¬ SentenceTheory.Models (AxiomSet.adjoin (fun _ : Sentence => False) ScopedFormula.falsity) E := by
  intro model
  exact model ScopedFormula.falsity (.inr rfl)

-- Existence is also observable on an empty carrier.
example (E : Empty → Empty → Prop) :
    ¬ SentenceTheory.Models (AxiomSet.adjoin (fun _ : Sentence => False)
      (ScopedFormula.ex (ScopedFormula.eqAt 0 0))) E := by
  intro model
  have truth := model _ (.inr rfl)
  obtain ⟨point, _⟩ := truth
  exact nomatch point

example {V : Type u} (E : V → V → Prop) (T : SentenceTheory) (inhabited : Nonempty V) :
    T.Models E ↔ T.toTheory.AssignmentValid E :=
  T.models_iff_toTheory E inhabited

-- Assignment validity explicitly retains its total-assignment meaning.
example (T : Theory) (E : Empty → Empty → Prop) : T.AssignmentValid E := by
  intro _ _ env
  exact nomatch env 0
