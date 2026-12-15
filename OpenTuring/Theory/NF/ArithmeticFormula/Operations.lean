module
public import OpenTuring.Theory.NF.ArithmeticFormula.Primitives
public import OpenTuring.Theory.NF.RecursionReading

/-! Literal formulas for addition and multiplication of finite cardinals.
Each formula defines the same least represented iteration relation as the
generic recursion library, including the totalized value off its domain. -/
@[expose] public section
namespace OpenTuring.Theory.NF.ArithmeticFormula
open OpenTuring.Logic.Membership UncheckedSetFormula
open OpenTuring.SetTheory.Arithmetic OpenTuring.SetTheory.Membership
open OpenTuring.SetTheory.FiniteCardinal
variable {V : Type u} {E : V → V → Prop}

def additionClosed (domain graph : Nat) : UncheckedSetFormula :=
  eachIn domain fun n => every fun x => implies (graphValue graph n x)
    (someSet fun next => someSet fun value => both (classSuccessor n next)
      (both (classSuccessor x value) (graphValue graph next value)))

def additionIteration (domain origin a b out : Nat) : UncheckedSetFormula :=
  every fun graph => implies (graphValue graph origin a)
    (implies (additionClosed domain graph) (graphValue graph b out))

def addition (domain origin a b out : Nat) : UncheckedSetFormula :=
  either (both (mem b domain) (additionIteration domain origin a b out))
    (both (neg (mem b domain)) (eq origin out))

def multiplicationClosed (domain origin a graph : Nat) : UncheckedSetFormula :=
  eachIn domain fun n => every fun x => implies (graphValue graph n x)
    (someSet fun next => someSet fun value => both (classSuccessor n next)
      (both (addition domain origin x a value) (graphValue graph next value)))

def multiplicationIteration (domain origin a b out : Nat) : UncheckedSetFormula :=
  every fun graph => implies (graphValue graph origin origin)
    (implies (multiplicationClosed domain origin a graph) (graphValue graph b out))

def multiplication (domain origin a b out : Nat) : UncheckedSetFormula :=
  either (both (mem b domain) (multiplicationIteration domain origin a b out))
    (both (neg (mem b domain)) (eq origin out))

theorem scope_additionClosed {d domain graph : Nat} (hd : domain < d) (hg : graph < d) :
    Scoped d (additionClosed domain graph) := by
  simp (disch := omega) only [additionClosed,scope_eachIn,scope_every,scope_impl,
    scope_graphValue,scope_someSet,scope_both,scope_classSuccessor,and_self]

theorem scope_addition {d domain origin a b out : Nat}
    (hd : domain < d) (hz : origin < d) (ha : a < d) (hb : b < d) (ho : out < d) :
    Scoped d (addition domain origin a b out) := by
  simp (disch := omega) only [addition,additionIteration,scope_either,scope_both,
    scope_mem,scope_every,scope_impl,scope_graphValue,scope_additionClosed,
    scope_neg,scope_eq,and_self]

theorem scope_multiplicationClosed {d domain origin a graph : Nat}
    (hd : domain < d) (hz : origin < d) (ha : a < d) (hg : graph < d) :
    Scoped d (multiplicationClosed domain origin a graph) := by
  simp (disch := omega) only [multiplicationClosed,scope_eachIn,scope_every,scope_impl,
    scope_graphValue,scope_someSet,scope_both,scope_classSuccessor,scope_addition,and_self]

theorem scope_multiplication {d domain origin a b out : Nat}
    (hd : domain < d) (hz : origin < d) (ha : a < d) (hb : b < d) (ho : out < d) :
    Scoped d (multiplication domain origin a b out) := by
  simp (disch := omega) only [multiplication,multiplicationIteration,scope_either,scope_both,
    scope_mem,scope_every,scope_impl,scope_graphValue,scope_multiplicationClosed,
    scope_neg,scope_eq,and_self]

variable (model : SetModel E) (data : Presentation E)
variable {d : Nat} {env : Nat → V} {default : V}

theorem holds_additionClosed {domain graph : Nat} (hd : domain < d) (hg : graph < d) :
    holds E (additionClosed domain graph) d env default ↔
      IterationClosed E (env domain) model.classSuccessor
        (fun _ x => model.classSuccessor x) data.zero (env graph) := by
  simp (disch := omega) only [additionClosed,holds_eachIn,holds_every,holds_implies,
    holds_graphValue,holds_someSet,holds_both,holds_classSuccessor,successor_iff model,
    Store.get_set,Store.get_set_other]
  constructor
  · intro h n x member edge
    obtain ⟨next,value,hn,hv,result⟩ := h n member x edge
    simpa only [← hn,← hv] using result
  · intro h n member x edge
    exact ⟨_,_,rfl,rfl,h n x member edge⟩

theorem holds_addition {domain origin a b out : Nat}
    (hd : domain < d) (hz : origin < d) (ha : a < d) (hb : b < d) (ho : out < d)
    (domainValue : env domain = data.domain) (zeroValue : env origin = data.zero) :
    holds E (addition domain origin a b out) d env default ↔
      (FiniteArithmetic.system model data).add model (env a) (env b) = env out := by
  simp (disch := omega) only [addition,additionIteration,holds_either,holds_both,
    holds_mem,holds_every,holds_implies,holds_graphValue,holds_additionClosed model data,
    holds_neg,holds_eq,Store.get_set,Store.get_set_other,domainValue,zeroValue]
  exact ((FiniteArithmetic.system model data).recurse_eq_iff model
    (base := id) (step := fun _ x => (FiniteArithmetic.system model data).succ x)
    (NaturalSystem.identity_defined model) (FiniteArithmetic.system model data).successorStep_defined
    (env a) (env b) (env out)).symm

theorem holds_multiplicationClosed {domain origin a graph : Nat}
    (hd : domain < d) (hz : origin < d) (ha : a < d) (hg : graph < d)
    (domainValue : env domain = data.domain) (zeroValue : env origin = data.zero) :
    holds E (multiplicationClosed domain origin a graph) d env default ↔
      IterationClosed E data.domain model.classSuccessor
        (fun parameter x => (FiniteArithmetic.system model data).add model x parameter)
        (env a) (env graph) := by
  simp (disch := first | omega | (simp (disch := omega) only [Store.get_set_other,domainValue,zeroValue])) only [multiplicationClosed,holds_eachIn,holds_every,holds_implies,
    holds_graphValue,holds_someSet,holds_both,holds_classSuccessor,successor_iff model,
    holds_addition model data, Store.get_set,Store.get_set_other,domainValue]
  constructor
  · intro h n x member edge
    obtain ⟨next,value,hn,hv,result⟩ := h n member x edge
    simpa only [← hn,← hv] using result
  · intro h n member x edge
    exact ⟨_,_,rfl,rfl,h n x member edge⟩

theorem holds_multiplication {domain origin a b out : Nat}
    (hd : domain < d) (hz : origin < d) (ha : a < d) (hb : b < d) (ho : out < d)
    (domainValue : env domain = data.domain) (zeroValue : env origin = data.zero) :
    holds E (multiplication domain origin a b out) d env default ↔
      (FiniteArithmetic.system model data).mul model (env a) (env b) = env out := by
  simp (disch := first | omega | (simp (disch := omega) only [Store.get_set_other,domainValue,zeroValue])) only [multiplication,multiplicationIteration,holds_either,holds_both,
    holds_mem,holds_every,holds_implies,holds_graphValue,holds_multiplicationClosed model data,
    holds_neg,holds_eq,Store.get_set,Store.get_set_other,domainValue,zeroValue]
  exact ((FiniteArithmetic.system model data).recurse_eq_iff model
    (base := fun _ => data.zero)
    (step := fun parameter x => (FiniteArithmetic.system model data).add model x parameter)
    (FiniteArithmetic.system model data).zeroBase_defined
    ((FiniteArithmetic.system model data).additionStep_defined model)
    (env a) (env b) (env out)).symm

end OpenTuring.Theory.NF.ArithmeticFormula
