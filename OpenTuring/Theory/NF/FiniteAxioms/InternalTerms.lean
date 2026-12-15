module
public import OpenTuring.Theory.NF.FiniteAxioms.Coding
public import OpenTuring.Theory.NF.FiniteAxioms.OperationSyntax
public import OpenTuring.FirstOrder.InternalTermIteration
public import OpenTuring.FirstOrder.ClosedQuotation

/-! The finite NF term operations on arbitrary internal syntax codes.
The operation templates are exactly the native signature's scoped terms.
Iteration counts are elements of the arithmetic model. -/
@[expose] public section
namespace OpenTuring.Theory.NF.FiniteAxioms.InternalTerms
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open OpenTuring.FirstOrder

variable {V : Type u} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

noncomputable def term {k n : Nat} (template : ClosedSemiterm language k)
    (arguments : Fin k → Bootstrapping.Semiterm V language n) :
    Bootstrapping.Semiterm V language n :=
  (⌜template⌝ : Bootstrapping.Semiterm V language k).subst arguments

noncomputable def formula {k n : Nat} (template : Semisentence language k)
    (arguments : Fin k → Bootstrapping.Semiterm V language n) :
    Bootstrapping.Semiformula V language n :=
  (⌜template⌝ : Bootstrapping.Semiformula V language k).subst arguments

noncomputable def singleton {n : Nat} (x : Bootstrapping.Semiterm V language n) :=
  term (OperationSyntax.singleton #0) ![x]

noncomputable def pair {n : Nat} (x y : Bootstrapping.Semiterm V language n) :=
  term (OperationSyntax.pair #0 #1) ![x,y]

noncomputable def equal {n : Nat} (x y : Bootstrapping.Semiterm V language n) :=
  Bootstrapping.Semiformula.rel RelationSymbol.equal ![x,y]

noncomputable def member {n : Nat} (x y : Bootstrapping.Semiterm V language n) :=
  Bootstrapping.Semiformula.rel RelationSymbol.member ![x,y]

noncomputable def raise {n : Nat} (count : V) (x : Bootstrapping.Semiterm V language n) :=
  InternalTermIteration.typed count
    (⌜(OperationSyntax.singleton #0 : ClosedSemiterm language 1)⌝) x

noncomputable def singletonIterate {n : Nat} (count : V) (x : Bootstrapping.Semiterm V language n) :=
  InternalTermIteration.typed count
    (⌜(OperationSyntax.singletons #0 : ClosedSemiterm language 1)⌝) x

noncomputable def desingletonIterate {n : Nat} (count : V) (x : Bootstrapping.Semiterm V language n) :=
  InternalTermIteration.typed count
    (⌜(OperationSyntax.desingletons #0 : ClosedSemiterm language 1)⌝) x

noncomputable def relationIterate {n : Nat} (count : V) (x : Bootstrapping.Semiterm V language n) :=
  InternalTermIteration.typed count
    (⌜(OperationSyntax.relationLift #0 : ClosedSemiterm language 1)⌝) x

@[simp] theorem raise_zero {n : Nat} (x : Bootstrapping.Semiterm V language n) : raise 0 x = x := by
  simp [raise]

@[simp] theorem raise_succ {n : Nat} (count : V) (x : Bootstrapping.Semiterm V language n) :
    raise (count+1) x = singleton (raise count x) := by
  simp [raise,singleton,term]

end OpenTuring.Theory.NF.FiniteAxioms.InternalTerms
