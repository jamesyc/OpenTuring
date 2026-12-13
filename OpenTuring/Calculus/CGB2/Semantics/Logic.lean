module
public import OpenTuring.Calculus.CGB2.Semantics.Freshness
@[expose] public section

namespace OpenTuring.Calculus.CGB2.Semantics
open Primitive OpenTuring.Calculus.CGB2

theorem axiom_A16_valid {V : Type u} (mem : V → V → Prop) (s : Nat → V) (a d h : Nat) :
    Holds mem s (cAxA16 a d h) := by
  simp only [cAxA16, holds_implication, holds_quantifier, holds_falsum]
  intro first second
  apply Classical.byContradiction
  intro missing
  apply second
  intro v
  apply first v
  intro all
  apply missing
  simpa only [update_twice, update_current] using all (s h)

theorem axiom_A5_valid {V : Type u} (mem : V → V → Prop) (s : Nat → V) (a d h : Nat) :
    Holds mem s (cAxA5' a d h) := by
  simp only [cAxA5', holds_implication, holds_quantifier]
  by_cases same : d = a
  · subst a
    intro first x y
    simpa only [update_twice] using first y y
  · intro first x y
    simpa only [update_comm s same] using first y x

theorem axiom_A2_valid {V : Type u} (mem : V → V → Prop) (s : Nat → V) (d h : Nat) :
    Holds mem s (cAxA2 d h) := by
  simp only [cAxA2, holds_implication, holds_quantifier, holds_inequality, holds_falsum]
  intro all
  apply all (s d)
  by_cases same : d = h
  · subst d; rfl
  · simp only [OpenTuring.Store.set, same, ↓reduceIte]

theorem axiom_A7_valid {V : Type u} (mem : V → V → Prop) (s : Nat → V) (a d h u : Nat) :
    Holds mem s (cAxA7 a d h u) := by
  simp only [cAxA7, holds_implication]
  intro first second _
  exact Classical.byContradiction (fun missing =>
    missing (second (first (fun value => (missing value).elim))))

/-- The remaining nonlogical native schema, with exactly its original
numerical side conditions. This is a model property, not a consequence of
syntactic consistency asserted by this file. -/
def GateValid {V : Type u} (mem : V → V → Prop) : Prop :=
  ∀ a d h, a ≠ d → a ≠ h → ∀ s, Holds mem s (cAxG a d h)

/-- Ordinary-inequality semantics is sound for every native Hilbert
inference whenever the decoded gate schema is valid. -/
theorem base_sound {V : Type u} {mem : V → V → Prop} (gate : GateValid mem)
    {p : Nat} (proof : CGB2Proof p) (s : Nat → V) : Holds mem s p := by
  induction proof generalizing s with
  | ax0 => exact holds_zero mem s
  | axA16 a d h => exact axiom_A16_valid mem s a d h
  | axA5' a d h => exact axiom_A5_valid mem s a d h
  | axA2 d h => exact axiom_A2_valid mem s d h
  | axA7 a d h u _ => exact axiom_A7_valid mem s a d h u
  | axG a d h differentD differentH => exact gate a d h differentD differentH s
  | mp implication antecedent ihI ihA => exact (holds_implication mem s _ _).mp (ihI s) (ihA s)
  | gen x proof ih =>
    apply (holds_quantifier mem s x _).mpr
    intro v
    exact ih (OpenTuring.Store.set s x v)

end OpenTuring.Calculus.CGB2.Semantics
