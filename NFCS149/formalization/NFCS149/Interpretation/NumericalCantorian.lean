module
public import NFCS149.Interpretation.NumericalAlgebra
public import OpenTuring.Calculus.Applicative.FirstOrder.RowReadback

/-! The literal seventh row survives the positive-domain algebra and every
finite congruence splitting. Both occurrences of argument zero are replaced by
the proved positive representative. No congruence for the witness operation is
assumed; header congruence is derived from the extensionality witness theorem.
-/
@[expose] public section

namespace NFCS149.Interpretation.NumericalAlgebra
open NFCS149.Calculus
open OpenTuring.Calculus.BinaryImplication
open OpenTuring.Calculus.Applicative
local infixl:70 " ⋆ " => I

/-- Headers respect the derived positive congruence, although arbitrary odd
witness codes were never assumed congruent. -/
theorem header_congr {x y : Nat} (same : Eqn x y) : Eqn (H x) (H y) :=
  Eqn.ofRows (RowAlgebra.header_congr same.toRows)

/-- The positive representative can replace an argument zero after a change
of the function value as well. -/
theorem Eqn.zero_to_base {f g : Nat} (same : Eqn f g) : Eqn (f ⋆ 0) (g ⋆ base) :=
  Eqn.ofRows (RowAlgebra.Eqn.zero_to_base same.toRows)

def diagonal (s : Nat) := E s s
def initial (s : Nat) := s ⋆ (diagonal s ⋆ base)
def read (s x : Nat) := s ⋆ H x
def project (s x : Nat) := s ⋆ (x ⋆ s ⋆ base)
def sampled (s : Nat) := read s (project s (read s (initial s)))

theorem initial_positive {s : Nat} (hs : 0 < s) : 0 < initial s := positive_left _ hs
theorem read_positive {s : Nat} (hs : 0 < s) (x : Nat) : 0 < read s x := positive_left _ hs
theorem project_positive {s : Nat} (hs : 0 < s) (x : Nat) : 0 < project s x := positive_left _ hs
theorem sampled_positive {s : Nat} (hs : 0 < s) : 0 < sampled s := positive_left _ hs

private theorem raw_diagonal : RowAlgebra.RawDiagonal primitive PositiveCode Rel := by
  intro s x hs hx
  have row := generated_row .cantorian s 0 x ⟨hx,fun _ => hs⟩
  rw [value_cantorian] at row
  exact row

/-- The two raw zero arguments in the literal CS equation have now both been
replaced using the six-row derived algebra. -/
theorem cantorian_row {s x : Nat} (hs : 0 < s) (hx : 0 < x) :
    Eqn (D (initial s) (sampled s) ⋆ (s ⋆ x)) (diagonal s ⋆ H x) :=
  Eqn.ofRows (RowAlgebra.diagonal_eqn raw_diagonal hs hx)

theorem positive_readback : FirstOrder.ReadbackLaws
    (RowAlgebra.readbackOperations (s := primitive) (P := PositiveCode) (R := Rel))
    positiveRelation :=
  (RowAlgebra.readback_laws raw_diagonal).weaken (fun {x y} h => (positiveRelation_iff x y).mpr h)

/-- The target equation in the abstract positive signature. -/
def cantorianLeft (s x : Positive) : Positive :=
  signature.app
    (Splitting.T signature ⟨sampled s.val,sampled_positive s.property⟩
      ⟨initial s.val,initial_positive s.property⟩)
    (signature.app s x)

def cantorianRight (s x : Positive) : Positive :=
  signature.app (signature.argument s s) ⟨H x.val,header_positive x.val⟩

theorem positive_cantorian (s x : Positive) :
    positiveRelation (cantorianLeft s x) (cantorianRight s x) :=
  positive_readback.diagonal s x

/-- Every extension of the numerical relation retains the entire CS equation,
including the raw-code diagonal witness. -/
theorem cantorian_persists {U : Positive → Positive → Prop}
    (contains : Splitting.Below positiveRelation U) (s x : Positive) :
    U (cantorianLeft s x) (cantorianRight s x) := contains (positive_cantorian s x)

/-- Finite splitting simultaneously retains the ordinary laws and all seventh
row instances. This is the algebraic finite-satisfaction prerequisite; it is
not yet an internal arithmetic refutation transformation. -/
theorem finite_split_with_cantorian (no_contradiction : ¬Generated 2)
    (pairs : List (Positive × Positive)) :
    ∃ U, Splitting.Below positiveRelation U ∧ Splitting.Congruence signature U ∧
      Splitting.PositiveLaws signature U ∧ Splitting.Proper U ∧
      ¬U (Splitting.eye signature) (Splitting.K signature (Splitting.eye signature)) ∧
      (∀ pair ∈ pairs, Splitting.Split signature U pair.1 pair.2) ∧
      ∀ s x, U (cantorianLeft s x) (cantorianRight s x) := by
  obtain ⟨U,contains,congruence,laws,proper,separate,splits⟩ := finite_split no_contradiction pairs
  exact ⟨U,contains,congruence,laws,proper,separate,splits,cantorian_persists contains⟩

end NFCS149.Interpretation.NumericalAlgebra
