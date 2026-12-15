module
public import NFCS149.Interpretation.Diagonal
public import OpenTuring.Calculus.Applicative.NumericTerms

/-! A shared, well-founded value for every numeral, and soundness of all seven
rows in an extensional applicative algebra with the displayed diagonal law.
The last theorem obtains that law from the two explicit graph constructors of
`Selector.diagonal_exists`. Instantiating those constructors and the algebra
in NF is a separate set-theoretic task; this file does not assume an NF model.
-/
@[expose] public section

namespace NFCS149.Interpretation.Values
open NFCS149.Calculus
open OpenTuring.Calculus.Applicative
open OpenTuring.Calculus.BinaryImplication

variable {V : Type u} (a : Algebra V) (d : V → V)

noncomputable def operations : NumericTerms.Operations V where
  app := a.app
  zero := a.base
  one := a.point
  header := a.test
  diagonal := d
  witness := a.witness

noncomputable def interpretation : Diagonal.TermInterpretation a.toTester where
  value := NumericTerms.value (operations a d)
  zero := NumericTerms.value_zero _
  application := NumericTerms.value_atom _ a.base_fixed
  header := fun _ hc => NumericTerms.value_header _ hc

local notation "v" => Diagonal.TermInterpretation.value (interpretation a d)

theorem value_one : v 1 = a.point := NumericTerms.value_one _

theorem value_diagonal {n : Nat} (positive : 0 < n) :
    v (csDiagonal n) = d (v n) := NumericTerms.value_diagonal _ positive

/-- A diagonal code is chosen by raw numeral equality. Distinct codes use an
ordinary extensionality witness, including when their values happen to agree. -/
theorem witness_separates {c : Nat} (positive : 0 < c) (b : Nat) :
    a.app (v c) (v (E c b)) = a.app (v b) (v (E c b)) → v c = v b := by
  intro same
  by_cases codes : c = b
  · subst b
    rfl
  · have h := NumericTerms.value_witness (operations a d) positive b
    rw [ite_eq_right codes] at h
    change v (E c b) = a.witness (v c) (v b) at h
    rw [h] at same
    exact a.witness_separates _ _ same

/-- Extensionality row: the two testers agree in both equality cases. -/
theorem extensional_row (x b c : Nat) (positive : 0 < c) :
    v (I (I (H (I c (E c b))) (I b (E c b))) (I x b)) =
      v (I (I (H c) b) (I x c)) := by
  have inner_positive : 0 < I c (E c b) :=
    Nat.lt_of_lt_of_le positive (atom_left_le _ _)
  simp only [(interpretation a d).application,
    (interpretation a d).header _ inner_positive,
    (interpretation a d).header _ positive]
  classical
  by_cases values : v c = v b
  · rw [values]
    rw [a.yes, a.yes]
  · have applications : a.app (v c) (v (E c b)) ≠ a.app (v b) (v (E c b)) :=
      fun h => values (witness_separates a d positive b h)
    rw [a.no _ _ applications, a.no _ _ values]

/-- Every row is interpreted using one common assignment to raw numerals. -/
theorem relationLaws (diagonal : ∀ f, a.toTester.Law f (d f)) :
    RelationLaws (fun x y => v x = v y) where
  seed := rfl
  konst := by
    intro x c hc
    simp only [(interpretation a d).application,
      (interpretation a d).zero, (interpretation a d).header _ hc]
    exact a.retrieve _ _
  tester := by
    intro x b c hc same
    simp only [(interpretation a d).application, (interpretation a d).header _ hc]
    rw [same]
    exact a.yes _ _
  extensional := extensional_row a d
  congruence := by
    intro x y c _ same
    simp only [(interpretation a d).application, same]
  composition := by
    intro x b c hc
    simp only [(interpretation a d).application, (interpretation a d).header _ hc,
      value_one]
    exact a.composition _ _ _
  transitivity := by
    intro x y c _ xy xc
    exact xy.symm.trans xc
  cantorian := by
    intro n c hc hn
    rw [(interpretation a d).left_value hn, (interpretation a d).right_value n hc,
      value_diagonal a d hn]
    exact diagonal (v n) (v c)

theorem generated_ne_two (diagonal : ∀ f, a.toTester.Law f (d f)) :
    ¬ Generated 2 := by
  apply NFCS149.Calculus.generated_ne_two (relationLaws a d diagonal)
  intro collapsed
  have zero := (interpretation a d).zero
  have one := value_one a d
  rw [zero, one] at collapsed
  exact a.point_ne_base collapsed.symm

/-- Soundness obtained from the two actual forms of represented graphs used
in the diagonal construction. Their set-theoretic realization is explicit in
these hypotheses and is not silently included in `Algebra`. -/
theorem generated_ne_two_of_graphs
    (singleton_case : ∀ u, ∃ w, a.app w a.base = u ∧
      ∀ h, h ≠ a.base → a.app w h = a.failure)
    (range_readback : ∀ f, a.toSelector.SampleIdentity f →
      ∃ w, ∀ h, a.app w h = a.app f (a.app (a.app a.base h) a.base)) :
    ¬ Generated 2 := by
  have witnesses := a.toSelector.diagonal_exists singleton_case range_readback
  let diagonal : V → V := fun f => Classical.choose (witnesses f)
  exact generated_ne_two a diagonal (fun f => Classical.choose_spec (witnesses f))

end NFCS149.Interpretation.Values
