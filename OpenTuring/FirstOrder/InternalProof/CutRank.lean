module
public import OpenTuring.FirstOrder.InternalProof.Restrictions

/-! # Internal cut-degree bounds

These predicates inspect the actual Foundation derivation nodes. A zero bound
forbids every cut; a successor bound permits cuts of strictly smaller formula
complexity. All bounds range over the arithmetic model, not external naturals.
-/
@[expose] public section
namespace OpenTuring.FirstOrder.InternalProof

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable {L : Language} [L.Encodable] [L.LORDefinable]
variable (L) in
/-- Only cut nodes are constrained. -/
def CutAllowed (bound d : V) : Prop :=
  ∀ s p left right, d = cutRule s p left right → formulaComplexity L p < bound

variable (T : Theory L) [T.Δ₁]

/-- A proof with cut formulas of complexity strictly below `bound`. -/
def Ranked (bound d : V) : Prop := Restricted T (CutAllowed L bound) d

/-- A sequent has an actual proof satisfying the specified cut bound. -/
def DerivableBelow (bound sequent : V) : Prop :=
  ∃ d, fstIdx d = sequent ∧ Ranked T bound d

/-- No cut constructor occurs anywhere in the internally finite proof. -/
abbrev CutFree (d : V) : Prop := Ranked T 0 d

variable {T}

theorem cutAllowed_defined : ℒₒᵣ-relation (CutAllowed (V := V) L) := by
  unfold CutAllowed
  definability

namespace CutAllowed

theorem mono {small large d : V} (h : CutAllowed L small d) (bound : small ≤ large) :
    CutAllowed L large d := by
  intro s p left right eq
  exact lt_of_lt_of_le (h s p left right eq) bound

@[simp] theorem axL (bound s p : V) : CutAllowed L bound (Bootstrapping.axL s p) := by
  simp [CutAllowed,Bootstrapping.axL,cutRule]

@[simp] theorem verum (bound s : V) : CutAllowed L bound (verumIntro s) := by
  simp [CutAllowed,verumIntro,cutRule]

@[simp] theorem andIntro (bound s p q left right : V) :
    CutAllowed L bound (Bootstrapping.andIntro s p q left right) := by
  simp [CutAllowed,Bootstrapping.andIntro,cutRule]

@[simp] theorem orIntro (bound s p q child : V) :
    CutAllowed L bound (Bootstrapping.orIntro s p q child) := by
  simp [CutAllowed,Bootstrapping.orIntro,cutRule]

@[simp] theorem allIntro (bound s p child : V) :
    CutAllowed L bound (Bootstrapping.allIntro s p child) := by
  simp [CutAllowed,Bootstrapping.allIntro,cutRule]

@[simp] theorem exsIntro (bound s p term child : V) :
    CutAllowed L bound (Bootstrapping.exsIntro s p term child) := by
  simp [CutAllowed,Bootstrapping.exsIntro,cutRule]

@[simp] theorem weakening (bound s child : V) : CutAllowed L bound (wkRule s child) := by
  simp [CutAllowed,wkRule,cutRule]

@[simp] theorem shifting (bound s child : V) : CutAllowed L bound (shiftRule s child) := by
  simp [CutAllowed,shiftRule,cutRule]

@[simp] theorem cut (bound s p left right : V) :
    CutAllowed L bound (cutRule s p left right) ↔ formulaComplexity L p < bound := by
  simp [CutAllowed,cutRule]
  constructor
  · intro h
    exact h s p left right rfl rfl rfl rfl
  · intro h s' p' left' right' _ hp _ _
    simpa only [← hp] using h

@[simp] theorem nonlogical (bound s p : V) : CutAllowed L bound (axm s p) := by
  simp [CutAllowed,axm,cutRule]

end CutAllowed

theorem ranked_defined : ℒₒᵣ-relation (Ranked (V := V) T) := by
  exact restricted_relation_defined cutAllowed_defined

theorem derivableBelow_defined : ℒₒᵣ-relation (DerivableBelow (V := V) T) := by
  let := ranked_defined (V := V) (T := T)
  unfold DerivableBelow
  definability

namespace Ranked

theorem derivation {bound d : V} (h : Ranked T bound d) : Derivation T d :=
  Restricted.derivation h

theorem mono {small large d : V} (h : Ranked T small d) (bound : small ≤ large) :
    Ranked T large d := Restricted.mono h fun _ permitted => permitted.mono bound

theorem cut_bound {bound s p left right : V}
    (h : Ranked T bound (cutRule s p left right)) : formulaComplexity L p < bound :=
  CutAllowed.cut _ _ _ _ _ |>.mp (Restricted.allowed h)

theorem no_cut {s p left right : V} : ¬CutFree T (cutRule s p left right) := by
  intro h
  simpa using h.cut_bound

end Ranked
end OpenTuring.FirstOrder.InternalProof
