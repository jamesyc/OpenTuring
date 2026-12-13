module
public import OpenTuring.Calibration.Interpretation.MembershipTemplates
public import OpenTuring.Calibration.Interpretation.RelationalTheory
public import OpenTuring.Arithmetic.Interpretation.StandardAxioms
public import OpenTuring.Arithmetic.Interpretation.StandardSemantics

open OpenTuring.Logic.Membership
@[expose] public section

namespace OpenTuring.Calibration

open OpenTuring.Calculus.RelationEquations

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic
open OpenTuring.Logic.Membership (UncheckedSetFormula)
open OpenTuring.Arithmetic.Interpretation (Interp)

instance {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] :
    OpenTuring.FirstOrder.RelationalLanguage GraphLanguage V where
  noFunc _ _ := graphLanguage_no_function

def naturalName : Semisentence FilterLanguage 1 :=
  namedMembership 1 (UncheckedSetFormula.natObject 0 1)

def numeralName (value : Nat) : Semisentence FilterLanguage 1 :=
  namedMembership 1 (UncheckedSetFormula.numeral value 0 1)

def sameName : Semisentence FilterLanguage 2 :=
  namedMembership 2 (.eq 0 1)

/-- Read a named natural number as itself, with zero as the value of
every other algebra element. The output is always a named natural. -/
def readsName : Semisentence FilterLanguage 2 :=
  (naturalName ⇜ ![.bvar 1]) ⋏
  (((naturalName ⇜ ![.bvar 0]) ⋏ sameName) ⋎
    (∼(naturalName ⇜ ![.bvar 0]) ⋏ (numeralName 0 ⇜ ![.bvar 1])))

def arithmeticTemplate (arity : Nat) (p : UncheckedSetFormula) : Semisentence FilterLanguage arity :=
  ∃¹^[arity] (Matrix.conj (fun i : Fin arity =>
    readsName ⇜ ![.bvar (i.addNat arity),.bvar (i.addCast arity)]) ⋏
    (namedMembership arity (p arity) ⇜ fun i => .bvar (i.addCast arity)))

def markedTemplate (arity : Nat) (p : UncheckedSetFormula) : Semisentence GraphLanguage (arity+1) :=
  OpenTuring.FirstOrder.Relationalization.graphFormula (Rew.bShift ▹ arithmeticTemplate arity p)

/-- The filter algebra interprets arithmetic through its named point
quotient. The extra marker is a dummy parameter for the proof transport. -/
def filterInterpretation : Interp GraphLanguage where
  mark := ⊤
  dom := ⊤
  eq := markedTemplate 2 (UncheckedSetFormula.eq 1 0)
  lt := markedTemplate 2 (UncheckedSetFormula.mem 1 0)
  zero := markedTemplate 1 (UncheckedSetFormula.numeral 0 0)
  one := markedTemplate 1 (UncheckedSetFormula.numeral 1 0)
  add := markedTemplate 3 (UncheckedSetFormula.addition 2 1 0)
  mul := markedTemplate 3 (UncheckedSetFormula.multiplication 2 1 0)

end OpenTuring.Calibration
