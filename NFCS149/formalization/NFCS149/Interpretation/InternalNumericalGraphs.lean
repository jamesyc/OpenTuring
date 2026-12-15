module
public import NFCS149.Interpretation.InternalNumericalRows
public import OpenTuring.Calculus.Applicative.InternalSplitting.Signature

/-! Fixed arithmetic graphs for the actual positive combinators. Each graph
is assembled from the literal polynomial constructor graphs; the fixed
combinators are not additional constants of the arithmetic language. -/
@[expose] public section
namespace NFCS149.Interpretation.InternalNumerical
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open OpenTuring.Calculus.Applicative
open RowAlgebra.Primitive
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]

noncomputable abbrev K : V → V := primitive.constant
noncomputable abbrev D : V → V → V := primitive.test
noncomputable abbrev J : V := primitive.identity
noncomputable abbrev B : V := primitive.base
noncomputable abbrev C : V → V → V := primitive.composition
noncomputable abbrev Q : V := primitive.auxiliary
noncomputable abbrev S : V := primitive.substitution
noncomputable abbrev T : V := primitive.tester

def appGraph : 𝚺ᴬ₁.Semisentence 3 :=
  OpenTuring.Calculus.BinaryImplication.NativePA.atomDef.ofZero _
def argumentGraph : 𝚺ᴬ₁.Semisentence 3 :=
  OpenTuring.Calculus.BinaryImplication.NativePA.impDef.ofZero _

instance app_defined : 𝚺ᴬ₁-Function₂ (I : V → V → V) via appGraph :=
  OpenTuring.Calculus.BinaryImplication.NativePA.atom_defined.of_zero
instance argument_defined : 𝚺ᴬ₁-Function₂ (E : V → V → V) via argumentGraph :=
  OpenTuring.Calculus.BinaryImplication.NativePA.imp_defined.of_zero

noncomputable def headerGraph : 𝚺ᴬ₁.Semisentence 2 := .mkSigma
  “out x. !argumentGraph out 0 x”
noncomputable def constantGraph : 𝚺ᴬ₁.Semisentence 2 := .mkSigma
  “out x. ∃ h, !headerGraph h x ∧ !appGraph out 0 h”
noncomputable def testGraph : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “out x y. ∃ h, !headerGraph h x ∧ !appGraph out h y”
noncomputable def identityGraph : 𝚺ᴬ₁.Semisentence 1 := .mkSigma
  “out. !testGraph out 1 1”
noncomputable def baseGraph : 𝚺ᴬ₁.Semisentence 1 := .mkSigma
  “out. ∃ j d, !identityGraph j ∧ !testGraph d j j ∧ !appGraph out d 0”
noncomputable def compositionGraph : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “out c b. ∃ k f, !constantGraph k c ∧ !appGraph f 1 k ∧ !appGraph out f b”
noncomputable def auxiliaryGraph : 𝚺ᴬ₁.Semisentence 1 := .mkSigma
  “out. ∃ b c f k, !baseGraph b ∧ !compositionGraph c 1 b ∧
    !appGraph f 1 c ∧ !constantGraph k b ∧ !appGraph out f k”
noncomputable def substitutionGraph : 𝚺ᴬ₁.Semisentence 1 := .mkSigma
  “out. ∃ q, !auxiliaryGraph q ∧ !compositionGraph out 1 q”
noncomputable def testerGraph : 𝚺ᴬ₁.Semisentence 1 := .mkSigma
  “out. ∃ j, !identityGraph j ∧ !appGraph out 1 j”

instance header_defined : 𝚺ᴬ₁-Function₁ (H : V → V) via headerGraph :=
  .mk fun v => by simp [headerGraph,H,header]
instance constant_defined : 𝚺ᴬ₁-Function₁ (K : V → V) via constantGraph :=
  .mk fun v => by simp [constantGraph,K,constant]
instance test_defined : 𝚺ᴬ₁-Function₂ (D : V → V → V) via testGraph :=
  .mk fun v => by simp [testGraph,D,test]
instance identity_defined : 𝚺ᴬ₁-Function₀ (J : V) via identityGraph :=
  .mk fun v => by simp [identityGraph,J,identity]
instance base_defined : 𝚺ᴬ₁-Function₀ (B : V) via baseGraph :=
  .mk fun v => by simp [baseGraph,B,base]
instance composition_defined : 𝚺ᴬ₁-Function₂ (C : V → V → V) via compositionGraph :=
  .mk fun v => by simp [compositionGraph,C,composition]
instance auxiliary_defined : 𝚺ᴬ₁-Function₀ (Q : V) via auxiliaryGraph :=
  .mk fun v => by simp [auxiliaryGraph,Q,auxiliary]
instance substitution_defined : 𝚺ᴬ₁-Function₀ (S : V) via substitutionGraph :=
  .mk fun v => by simp [substitutionGraph,S,substitution]
instance tester_defined : 𝚺ᴬ₁-Function₀ (T : V) via testerGraph :=
  .mk fun v => by simp [testerGraph,T,tester]

noncomputable def numericalSignature : InternalSplitting.NumericalSignature V where
  tester := T
  substitution := S
  constant := K
  app := I
  argument := E
  tester_positive := RowAlgebra.final_tester_positive (R := Rel)
  substitution_positive := RowAlgebra.substitution_positive (R := Rel)
  constant_positive x _ := RowAlgebra.constant_positive (R := Rel) x
  app_positive x y hx _ := OpenTuring.Calculus.BinaryImplication.NativePA.atom_positive_left x y hx
  argument_positive x y _ _ := OpenTuring.Calculus.BinaryImplication.NativePA.imp_positive x y
  constantGraph := constantGraph
  appGraph := appGraph
  argumentGraph := argumentGraph
  constant_defined := constant_defined
  app_defined := app_defined
  argument_defined := argument_defined

end NFCS149.Interpretation.InternalNumerical
