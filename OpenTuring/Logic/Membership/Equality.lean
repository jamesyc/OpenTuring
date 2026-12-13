module
public import OpenTuring.Logic.Membership
@[expose] public section

namespace OpenTuring.Logic.Membership

/-- Equality reflexivity. -/
def fixedRefl : Formula := (.all (.eq 0 0))

/-- Equality symmetry. -/
def fixedSym : Formula := (.all (.all (.imp (.eq 1 0) (.eq 0 1))))

/-- Equality transitivity. -/
def fixedTrans : Formula := (.all (.all (.all (.imp (.eq 2 1) (.imp (.eq 1 0) (.eq 2 0))))))

/-- Membership respects equality in both arguments. -/
def fixedEqElem : Formula := (.all (.all (.all (.all (.imp (.eq 3 1) (.imp (.eq 2 0) (.imp (.mem 3 2) (.mem 1 0))))))))

variable {V : Type u} (mem : V → V → Prop)

@[simp] theorem eval_fixedRefl (env : Nat → V) : eval mem fixedRefl env := by
  simp [fixedRefl, eval]

@[simp] theorem eval_fixedSym (env : Nat → V) : eval mem fixedSym env := by
  simp only [fixedSym, eval, pushValue]
  exact fun x y h => h.symm

@[simp] theorem eval_fixedTrans (env : Nat → V) : eval mem fixedTrans env := by
  simp only [fixedTrans, eval, pushValue]
  exact fun x y z h₁ h₂ => h₁.trans h₂

@[simp] theorem eval_fixedEqElem (env : Nat → V) : eval mem fixedEqElem env := by
  simp only [fixedEqElem, eval, pushValue]
  intro x y z w hx hy h
  simpa only [← hx, ← hy] using h

end OpenTuring.Logic.Membership
