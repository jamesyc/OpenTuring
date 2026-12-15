module
public import OpenTuring.Arithmetic.CodedVector
public import OpenTuring.Arithmetic.FullInduction

/-! Coded finite application contexts in arithmetic models. The whole
context is a model-internal vector. Its entries and length need not be
standard. Parameters are read in reverse order so appending one tester
corresponds to one additional inner context. -/
@[expose] public section
namespace OpenTuring.Calculus.Applicative.InternalSplitting
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open OpenTuring.Arithmetic.CodedVector

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

def wrappingBlueprint (application : 𝚺ᴬ₁.Semisentence 3) : VecRec.Blueprint 2 where
  nil := .mkSigma “out parameters initial. out = initial”
  adjoin := .mkSigma “out tester rest previous parameters initial.
    ∃ n parameter inner, !lenDef n rest ∧ !nthDef parameter parameters n ∧
      !application inner parameter previous ∧ !application out tester inner”

variable (app : V → V → V) (graph : 𝚺ᴬ₁.Semisentence 3)
variable (defined : 𝚺ᴬ₁-Function₂ app via graph)

noncomputable def wrappingConstruction : VecRec.Construction V (wrappingBlueprint graph) where
  nil parameters := parameters 1
  adjoin parameters tester rest previous := app tester (app (parameters 0).[len rest] previous)
  nil_defined := .mk fun v => by simp [wrappingBlueprint]
  adjoin_defined := .mk fun v => by simp [wrappingBlueprint,defined.iff]

noncomputable def wrap (testers parameters initial : V) : V :=
  (wrappingConstruction app graph defined).result ![parameters,initial] testers

instance wrap_definable : 𝚺ᴬ₁-Function₃ (wrap app graph defined) :=
  (wrappingConstruction app graph defined).result_defined.to_definable

instance wrap_definable' (Γ m) : Γᴬ_[m+1]-Function₃ (wrap app graph defined) :=
  (wrap_definable app graph defined).of_sigmaOne

@[simp] theorem wrap_nil (parameters initial : V) : wrap app graph defined 0 parameters initial = initial := by
  simp [wrap,wrappingConstruction]

@[simp] theorem wrap_cons (tester rest parameters initial : V) :
    wrap app graph defined (tester ∷ rest) parameters initial =
      app tester (app parameters.[len rest] (wrap app graph defined rest parameters initial)) := by
  simp [wrap,wrappingConstruction]

theorem wrap_append_one (testers tester parameter parameters initial : V) :
    wrap app graph defined (appendVector testers (tester ∷ 0)) (parameter ∷ parameters) initial =
      wrap app graph defined testers parameters (app tester (app parameter initial)) := by
  induction testers using adjoin_ISigma1.pi1_succ_induction generalizing parameters initial with
  | hP =>
    have appDefined : 𝚺ᴬ₁-Function₂ app := defined.to_definable
    let : 𝚷ᴬ₁-Function₂ app := appDefined.of_sigmaOne
    definability
  | nil => simp
  | adjoin first rest ih => simp [ih]

def PositiveVector (values : V) : Prop := ∀ i < len values, 0 < values.[i]

instance positiveVector_definable : 𝚺ᴬ₁-Predicate (PositiveVector (V := V)) := by
  unfold PositiveVector
  definability

instance positiveVector_definable' (Γ m) : Γᴬ_[m+1]-Predicate (PositiveVector (V := V)) := by
  unfold PositiveVector
  definability

@[simp] theorem positiveVector_nil : PositiveVector (0 : V) := by simp [PositiveVector]

@[simp] theorem positiveVector_cons (first rest : V) :
    PositiveVector (first ∷ rest) ↔ 0 < first ∧ PositiveVector rest := by
  constructor
  · intro positive
    refine ⟨by simpa using positive 0 (by simp),?_⟩
    intro i within
    simpa using positive (i+1) (by simpa using within)
  · rintro ⟨firstPositive,restPositive⟩ i within
    rcases zero_or_succ i with rfl | ⟨i,rfl⟩
    · simpa using firstPositive
    · simpa using restPositive i (by simpa using within)

@[simp] theorem positiveVector_append (front back : V) :
    PositiveVector (appendVector front back) ↔ PositiveVector front ∧ PositiveVector back := by
  induction front using adjoin_ISigma1.pi1_succ_induction with
  | hP => definability
  | nil => simp
  | adjoin first rest ih => simp [ih,and_assoc]

theorem wrap_positive (closed : ∀ x y : V, 0 < x → 0 < y → 0 < app x y)
    {testers parameters initial : V} (testersPositive : PositiveVector testers)
    (parametersPositive : PositiveVector parameters) (enough : len testers ≤ len parameters)
    (initialPositive : 0 < initial) : 0 < wrap app graph defined testers parameters initial := by
  induction testers using adjoin_ISigma1.pi1_succ_induction with
  | hP => definability
  | nil => simpa using initialPositive
  | adjoin first rest ih =>
    obtain ⟨firstPositive,restPositive⟩ := (positiveVector_cons first rest).mp testersPositive
    rw [wrap_cons]
    apply closed _ _ firstPositive
    apply closed _ _ (parametersPositive (len rest) ?_)
    · exact ih restPositive (le_trans (by simp) enough)
    · exact lt_of_lt_of_le (lt_add_one _) (by simpa using enough)

end OpenTuring.Calculus.Applicative.InternalSplitting
