module
public import OpenTuring.Calculus.Applicative.Splitting
public import OpenTuring.Calculus.Applicative.InternalSplitting.Wrapping

/-! Definable numerical operations for the generic positive applicative
signature. Positivity is preserved by the concrete operations; neither
congruence nor any algebra law is part of this data. -/
@[expose] public section
namespace OpenTuring.Calculus.Applicative.InternalSplitting
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

structure NumericalSignature where
  tester : V
  substitution : V
  constant : V → V
  app : V → V → V
  argument : V → V → V
  tester_positive : 0 < tester
  substitution_positive : 0 < substitution
  constant_positive : ∀ x, 0 < x → 0 < constant x
  app_positive : ∀ x y, 0 < x → 0 < y → 0 < app x y
  argument_positive : ∀ x y, 0 < x → 0 < y → 0 < argument x y
  constantGraph : 𝚺ᴬ₁.Semisentence 2
  appGraph : 𝚺ᴬ₁.Semisentence 3
  argumentGraph : 𝚺ᴬ₁.Semisentence 3
  constant_defined : 𝚺ᴬ₁-Function₁ constant via constantGraph
  app_defined : 𝚺ᴬ₁-Function₂ app via appGraph
  argument_defined : 𝚺ᴬ₁-Function₂ argument via argumentGraph

variable {V}
namespace NumericalSignature
variable (s : NumericalSignature V)

abbrev Positive := {x : V // 0 < x}

def positiveSignature : Splitting.Signature (Positive (V := V)) where
  tester := ⟨s.tester,s.tester_positive⟩
  substitution := ⟨s.substitution,s.substitution_positive⟩
  constant x := ⟨s.constant x.val,s.constant_positive _ x.property⟩
  app x y := ⟨s.app x.val y.val,s.app_positive _ _ x.property y.property⟩
  argument x y := ⟨s.argument x.val y.val,s.argument_positive _ _ x.property y.property⟩

@[definability] instance constant_definable : 𝚺ᴬ₁-Function₁ s.constant := s.constant_defined.to_definable
@[definability] instance app_definable : 𝚺ᴬ₁-Function₂ s.app := s.app_defined.to_definable
@[definability] instance argument_definable : 𝚺ᴬ₁-Function₂ s.argument := s.argument_defined.to_definable

noncomputable abbrev wrap := InternalSplitting.wrap s.app s.appGraph s.app_defined

def relationFamily (base : V → V → Prop) (testers left right : V) : Prop :=
  ∀ parameters : V, PositiveVector parameters → len parameters = len testers →
    base (s.wrap testers parameters left) (s.wrap testers parameters right)

theorem relationFamily_definable {base : V → V → Prop} (baseDefined : ℒₒᵣ-relation base) :
    ℒₒᵣ-relation₃ (s.relationFamily base) := by
  let := baseDefined
  unfold relationFamily
  definability

@[simp] theorem relationFamily_nil (base : V → V → Prop) (left right : V) :
    s.relationFamily base 0 left right ↔ base left right := by
  constructor
  · intro related
    simpa using related 0 positiveVector_nil rfl
  · intro related parameters _ _
    simpa using related

theorem relationFamily_append (base : V → V → Prop) (testers tester left right : V) :
    s.relationFamily base (OpenTuring.Arithmetic.CodedVector.appendVector testers (tester ∷ 0)) left right ↔
      ∀ parameter : V, 0 < parameter →
        s.relationFamily base testers
          (s.app tester (s.app parameter left)) (s.app tester (s.app parameter right)) := by
  constructor
  · intro related parameter positive parameters allPositive length
    have h := related (parameter ∷ parameters)
      ((positiveVector_cons _ _).mpr ⟨positive,allPositive⟩) (by simp [length])
    simpa only [wrap_append_one] using h
  · intro related parameters allPositive length
    rcases nil_or_adjoin parameters with rfl | ⟨parameter,parameters,rfl⟩
    · simp at length
    · obtain ⟨positive,restPositive⟩ := (positiveVector_cons _ _).mp allPositive
      have restLength : len parameters = len testers := by simpa using length
      simpa only [wrap_append_one] using related parameter positive parameters restPositive restLength

def positiveRelation (base : V → V → Prop) (testers : V)
    (left right : Positive (V := V)) : Prop := s.relationFamily base testers left.val right.val

theorem positiveRelation_append (base : V → V → Prop) (testers : V)
    (tester : Positive (V := V)) :
    s.positiveRelation base (OpenTuring.Arithmetic.CodedVector.appendVector testers (tester.val ∷ 0)) =
      Splitting.EquivAt s.positiveSignature (s.positiveRelation base testers) tester := by
  funext left right
  apply propext
  rw [positiveRelation,relationFamily_append]
  constructor
  · intro h parameter
    exact h parameter.val parameter.property
  · intro h parameter positive
    exact h ⟨parameter,positive⟩

end NumericalSignature
end OpenTuring.Calculus.Applicative.InternalSplitting
