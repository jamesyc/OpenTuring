module
public import OpenTuring.Encoding.Pairing.Cantor.Positive
public import NFCS149.Interpretation.NumericalCantorian
public import OpenTuring.Calculus.Applicative.CountableSplitting
public import OpenTuring.Calculus.Applicative.SplittingQuotient

/-! External simultaneous splitting of the positive numerical algebra.
The finite theorem remains available independently. The countable union and
quotient here are metatheoretic constructions; they are not a substitute for
the internal PA refutation reduction required by an independence theorem.
-/
@[expose] public section

namespace NFCS149.Interpretation.NumericalAlgebra
open OpenTuring.Calculus.Applicative
open OpenTuring.Encoding.Pairing
open NFCS149.Calculus

/-- The actual numeral enumeration supplies all splits, and inclusion retains
every literal seventh-row instance in the resulting relation. -/
theorem split_model (no_contradiction : ¬Generated 2) :
    ∃ U, Splitting.Below positiveRelation U ∧ Splitting.Congruence signature U ∧
      Splitting.PositiveLaws signature U ∧ Splitting.Proper U ∧
      ¬U (Splitting.eye signature) (Splitting.K signature (Splitting.eye signature)) ∧
      (∀x y, Splitting.Split signature U x y) ∧
      ∀s x, U (cantorianLeft s x) (cantorianRight s x) := by
  obtain ⟨U,contains,congruence,laws,proper,separate,splits⟩ :=
    Splitting.countable_split positive_congruence positive_laws (proper no_contradiction)
      Cantor.positivePair Cantor.positivePair_covers
  exact ⟨U,contains,congruence,laws,proper,separate,splits,cantorian_persists contains⟩

/-- The ordinary part has an actual nontrivial extensional quotient with all
splits. Turning this into a Boolean membership interpretation, and carrying the
extra CS operations through that interpretation, are additional theorems. -/
theorem split_quotient_exists (no_contradiction : ¬Generated 2) :
    ∃ (A : Type) (s : Splitting.Signature A),
      Splitting.PositiveLaws s Eq ∧ Splitting.Total s ∧
      Splitting.eye s ≠ Splitting.K s (Splitting.eye s) ∧
      (∀ a b, (∀x, s.app a x = s.app b x) → a = b) ∧
      (∀x y, x ≠ y →
        s.app (s.app (Splitting.W s (Splitting.eye s) (Splitting.K s (Splitting.eye s)))
          (Splitting.K s x)) y = Splitting.T s (Splitting.eye s) (Splitting.eye s)) ∧
      ∀x, s.app (s.app (Splitting.W s (Splitting.eye s) (Splitting.K s (Splitting.eye s)))
        (Splitting.K s x)) x ≠ Splitting.T s (Splitting.eye s) (Splitting.eye s) := by
  obtain ⟨U,_,congruence,laws,_,separate,splits,_⟩ := split_model no_contradiction
  have discriminator := congruence.calibrated laws separate splits
  exact ⟨congruence.Space,congruence.model laws,congruence.pass laws,
    congruence.split laws splits,congruence.nontrivial laws separate,
    fun a b => Splitting.extensional (congruence.pass laws),discriminator.1,discriminator.2⟩

end NFCS149.Interpretation.NumericalAlgebra
