module
public import OpenTuring.Calculus.CGB2.Codes
public import OpenTuring.Store
@[expose] public section

namespace OpenTuring.Calculus.CGB2.Primitive

open OpenTuring.Calculus.CGB2

/-- Named-variable primitive syntax for the numerical calculus.
`E` is the native relation symbol, not silently identified with inequality. -/
inductive Formula where
  | F : Formula
  | I : Formula → Formula → Formula
  | Q : Nat → Formula → Formula
  | N : Nat → Nat → Formula
  | E : Nat → Nat → Formula
  deriving DecidableEq, Repr

def Formula.code : Formula → Nat
  | .F => cF
  | .I a b => cI a.code b.code
  | .Q x a => cQ x a.code
  | .N x y => cM y x
  | .E x y => cE y x

def Formula.eval {V : Type u} (mem nativeE : V → V → Prop) :
    Formula → (Nat → V) → Prop
  | .F, _ => False
  | .I a b, s => a.eval mem nativeE s → b.eval mem nativeE s
  | .Q x a, s => ∀ v, a.eval mem nativeE (OpenTuring.Store.set s x v)
  | .N x y, s => ¬mem (s x) (s y)
  | .E x y, s => nativeE (s x) (s y)

def Formula.free : Formula → List Nat
  | .F => []
  | .I a b => a.free ++ b.free
  | .Q x a => a.free.filter (· != x)
  | .N x y | .E x y => [x, y]

theorem Formula.code_positive (f : Formula) : 0 < f.code := by
  cases f <;> simp only [Formula.code, cF, cI, cQ, cM, cE] <;> omega

/-- Formula codes are all distinct from the enumerator's halt code. -/
theorem Formula.code_ne_one (f : Formula) : f.code ≠ 1 := by
  cases f <;> simp only [Formula.code, cF, cI, cQ, cM, cE] <;> omega

end OpenTuring.Calculus.CGB2.Primitive
