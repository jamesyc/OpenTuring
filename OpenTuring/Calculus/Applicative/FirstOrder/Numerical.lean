module
public import OpenTuring.Calculus.Applicative.FirstOrder.Coding
public import OpenTuring.Calculus.Applicative.InternalSplitting.Signature
public import OpenTuring.FirstOrder.InternalTermEvaluation.Positivity
public import OpenTuring.FirstOrder.InternalBooleanEvaluation.Instances

/-! A numerical presentation of the finite applicative signature. Its
operations, arithmetic evaluator, and positivity are kept separate from all
congruence and readback laws. The only interpretation requirement is literal
agreement of the evaluator with the seven function symbols. -/
@[expose] public section
namespace OpenTuring.Calculus.Applicative.FirstOrder
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open InternalSplitting
open OpenTuring.FirstOrder.InternalTermEvaluation OpenTuring.FirstOrder.InternalBooleanEvaluation
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

def rawOperations (s : NumericalSignature V) (base : V) (header : V → V) : Operations V where
  tester := s.tester
  substitution := s.substitution
  constant := s.constant
  app := s.app
  argument := s.argument
  base := base
  header := header

structure NumericalPresentation where
  signature : NumericalSignature V
  base : V
  header : V → V
  base_positive : 0 < base
  header_positive : ∀ x, 0 < x → 0 < header x
  algebra : Algebra V
  compatible : algebra.Compatible (structureOf (rawOperations signature base header) (fun _ _ => False))

namespace NumericalPresentation
variable (p : NumericalPresentation (V := V))

def operations : Operations V := rawOperations p.signature p.base p.header

def positiveOperations : Operations {x : V // 0 < x} where
  toSignature := p.signature.positiveSignature
  base := ⟨p.base,p.base_positive⟩
  header x := ⟨p.header x.val,p.header_positive _ x.property⟩

theorem compatible_with (R : V → V → Prop) : p.algebra.Compatible (structureOf p.operations R) :=
  fun symbol values => p.compatible symbol values

local instance (arity : Nat) : GödelQuote (FunctionSymbol arity) V :=
  Bootstrapping.gödelQuoteFunc (L := language) arity

theorem function_quote (arity symbol : V) (recognized : language.IsFunc arity symbol) :
    ∃ n : Nat, ∃ f : FunctionSymbol n, arity = (n : V) ∧ symbol = ⌜f⌝ := by
  change V ⊧/![arity,symbol] functionRecognition.formula.val at recognized
  simp only [functionRecognition] at recognized
  simp at recognized
  rcases recognized with ⟨rfl,small⟩ | ⟨rfl,small⟩ | ⟨rfl,small⟩
  · have three : (2 : V) + 1 = 3 := two_add_one_eq_three
    have small' : symbol ≤ (2 : V) := lt_succ_iff_le.mp (by simpa only [three] using small)
    rcases le_two_iff_eq_zero_or_one_or_two.mp small' with rfl | rfl | rfl
    · exact ⟨0,.tester,rfl,rfl⟩
    · refine ⟨0,.substitution,rfl,?_⟩
      rw [Bootstrapping.quote_func_def (L := language)]
      change (1 : V) = ((1 : Nat) : V)
      simp
    · refine ⟨0,.base,rfl,?_⟩
      rw [Bootstrapping.quote_func_def (L := language)]
      change (2 : V) = ((2 : Nat) : V)
      simp
  · rcases (le_one_iff_eq_zero_or_one.mp (lt_two_iff_le_one.mp small)) with rfl | rfl
    · exact ⟨1,.constant,by simp,rfl⟩
    · refine ⟨1,.header,by simp,?_⟩
      rw [Bootstrapping.quote_func_def (L := language)]
      change (1 : V) = ((1 : Nat) : V)
      simp
  · rcases (le_one_iff_eq_zero_or_one.mp (lt_two_iff_le_one.mp small)) with rfl | rfl
    · exact ⟨2,.application,by simp,rfl⟩
    · refine ⟨2,.argument,by simp,?_⟩
      rw [Bootstrapping.quote_func_def (L := language)]
      change (1 : V) = ((1 : Nat) : V)
      simp

theorem values_of_length {n : Nat} {values : V} (length : len values = (n : V)) :
    matrixToVec (fun i : Fin n => values.[(i : V)]) = values := by
  apply nth_ext' (n : V) (by simp) length
  intro i within
  obtain ⟨j,rfl⟩ := eq_fin_of_lt_nat within
  exact matrixToVec_nth _ j

theorem preserves_positive : p.algebra.PreservesPositive language := by
  intro arity symbol values recognized length positive
  obtain ⟨n,f,rfl,rfl⟩ := function_quote arity symbol recognized
  rw [←values_of_length length,p.compatible]
  have positive' (i : Fin n) : 0 < values.[(i : V)] :=
    positive _ (by exact_mod_cast i.isLt)
  cases f with
  | tester => exact p.signature.tester_positive
  | substitution => exact p.signature.substitution_positive
  | base => exact p.base_positive
  | constant => exact p.signature.constant_positive _ (positive' 0)
  | header => exact p.header_positive _ (positive' 0)
  | application => exact p.signature.app_positive _ _ (positive' 0) (positive' 1)
  | argument => exact p.signature.argument_positive _ _ (positive' 0) (positive' 1)

noncomputable def termValue (t : Bootstrapping.Term V language) : V := p.algebra.eval language 0 1 t.val

theorem termValue_positive (t : Bootstrapping.Term V language) : 0 < p.termValue t :=
  p.algebra.closed_positive p.preserves_positive 0 1 (by simp) t.isSemiterm_zero

end NumericalPresentation

noncomputable def pairKeyGraph : 𝚺ᴬ₁.Semisentence 4 := .mkSigma
  “out arity symbol values. ∃ left right,
    !nthDef left values 0 ∧ !nthDef right values 1 ∧ !pairDef out left right”

noncomputable def pairKeys : AtomicKey language V where
  key _ _ values := ⟪values.[0],values.[1]⟫
  graph := pairKeyGraph
  defined := .mk fun v => by simp [pairKeyGraph]

theorem pairKeys_represents (s : Operations V) (R : V → V → Prop) :
    (pairKeys (V := V)).Represents (fun key => R (π₁ key) (π₂ key)) (structureOf s R) := by
  intro arity symbol values
  cases symbol
  simp [pairKeys,structureOf]
  rfl

namespace NumericalPresentation
variable (p : NumericalPresentation (V := V))

noncomputable def keys : AtomicKey language V := pairKeys.grounded p.algebra 1

theorem keys_shift : p.keys.ShiftInvariant := pairKeys.grounded_shift p.algebra 1

theorem instance_eval (R : V → V → Prop) {n : Nat} (formula : Semisentence language n)
    (shape : formula.Open) (arguments : Fin n → Bootstrapping.Term V language) (table : V)
    (correct : ∀ key ∈ p.keys.support ((⌜formula⌝ : Bootstrapping.Semiformula V language n).subst arguments).val,
      key ∈ table ↔ R (π₁ key) (π₂ key)) :
    p.keys.eval table ((⌜formula⌝ : Bootstrapping.Semiformula V language n).subst arguments).val = 1 ↔
      formula.Eval (s := structureOf p.operations R) (fun i => p.termValue (arguments i)) Empty.elim := by
  simpa only [keys,termValue,Nat.cast_one] using
    pairKeys.instance_eval p.algebra 1 (structureOf p.operations R) (p.compatible_with R)
      (fun key => R (π₁ key) (π₂ key)) (pairKeys_represents p.operations R) formula shape arguments table correct

end NumericalPresentation
end OpenTuring.Calculus.Applicative.FirstOrder
