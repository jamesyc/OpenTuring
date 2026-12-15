module

public import OpenTuring.Arithmetic.BetaTraces.Invariant
public import OpenTuring.Arithmetic.Model.Iteration

/-! Administrative headers above proofs in arbitrary PA models.
The header depth is represented by an internal beta-coded iteration.
-/

@[expose] public section
namespace OpenTuring.Calculus.Detachment.ModelHeaders

open _root_.FirstOrder _root_.FirstOrder.Language
open OpenTuring.FirstOrder OpenTuring.Arithmetic.Model
open OpenTuring.Arithmetic.Model.Iteration

variable {A : Type} [L_arith.Structure A]

noncomputable def Safe (imp : A → A → A) (seed : A) (proved : A → Prop) (value : A) : Prop :=
  ∃ depth root, proved root ∧ Iterates (imp seed) depth root value

variable (hPA : A ⊨ PA)
include hPA
variable {imp : A → A → A} {seed : A} {proved : A → Prop}

theorem defined (di : DefinableFun2 A imp) (dp : Definable1 A proved) :
    Definable1 A (Safe imp seed proved) := by
  apply FiniteDefinable.ex (R := fun (xs : Fin 1 → A) depth =>
    ∃ root, proved root ∧ Iterates (imp seed) depth root (xs 0))
  apply FiniteDefinable.ex
  exact (dp.reindex ![2]).and
    (Iteration.defined hPA (di.app₂ (.const seed) (.proj 0)) (.proj 1) (.proj 2) (.proj 0))

theorem proof {value : A} (valid : proved value) : Safe imp seed proved value :=
  ⟨zeroA A, value, valid, Iteration.zero hPA value⟩

theorem header {value : A} (safe : Safe imp seed proved value) :
    Safe imp seed proved (imp seed value) := by
  obtain ⟨depth, root, valid, ran⟩ := safe
  exact ⟨succA A depth, root, valid, Iteration.successor hPA ran⟩

theorem cases_iff (value : A) : Safe imp seed proved value ↔
    proved value ∨ ∃ child, value = imp seed child ∧ Safe imp seed proved child := by
  constructor
  · rintro ⟨depth, root, valid, ran⟩
    rcases pa_cases hPA depth with rfl | ⟨depth, rfl⟩
    · exact Or.inl ((Iteration.zero_iff hPA).mp ran ▸ valid)
    · obtain ⟨a, b, trace⟩ := ran
      obtain ⟨before, last⟩ := OpenTuring.Arithmetic.BetaTraces.last hPA trace
      exact Or.inr ⟨betaA A a b depth, last, depth, root, valid, a, b, before⟩
  · rintro (valid | ⟨child, rfl, safe⟩)
    · exact proof hPA valid
    · exact header hPA safe

theorem proved_of_atomic {atomic : A → Prop}
    (no_header : ∀ x, ¬atomic (imp seed x))
    {value : A} (safe : Safe imp seed proved value) (atom : atomic value) : proved value := by
  rcases (cases_iff hPA value).mp safe with valid | ⟨child, rfl, _⟩
  · exact valid
  · exact (no_header child atom).elim

theorem mp {atomic : A → Prop}
    (injective : ∀ {a b c d}, imp a b = imp c d → a = c ∧ b = d)
    (no_header : ∀ x, ¬atomic (imp seed x))
    (antecedent_atomic : ∀ {a b}, proved (imp a b) → atomic a)
    (detach : ∀ {a b}, proved (imp a b) → proved a → proved b)
    {a b : A} (conditional : Safe imp seed proved (imp a b))
    (antecedent : Safe imp seed proved a) : Safe imp seed proved b := by
  rcases (cases_iff hPA _).mp conditional with valid | ⟨child, equality, safe⟩
  · exact proof hPA (detach valid
      (proved_of_atomic hPA no_header antecedent (antecedent_atomic valid)))
  · exact (injective equality).2.symm ▸ safe

end OpenTuring.Calculus.Detachment.ModelHeaders
