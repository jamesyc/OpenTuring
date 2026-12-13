module
public import ZF155.Search.Compiler
public import OpenTuring.Calculus.GuardedHull.Transfer

@[expose] public section
namespace ZF155.Model
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open OpenTuring.Internal OpenTuring.ArithmeticModel
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
noncomputable section

open scoped Classical

theorem splitRules : OpenTuring.Calculus.GuardedHull.SplitRules (Produces (V := V)) where
  zero := produces_zero
  ordered a d h u le := produces_entry a d h u le (by simp [cAxA7])
  dist a d h := produces_entry a d h 0 (by simp) (by simp [entries])
  congr a d h := produces_entry a d h 0 (by simp) (by simp [entries])
  vac {a d h} ad ah := produces_entry a d h 0 (by simp)
    (by rw [entries, ite_eq_left (And.intro ad ah)]; simp)
  hull {a d h} ad ah := produces_entry a d h 0 (by simp)
    (by rw [entries, ite_eq_left (And.intro ad ah)]; simp)
  mp := produces_mp
  gen := produces_gen

theorem rules : OpenTuring.Calculus.GuardedHull.Rules (Produces (V := V)) := splitRules.toRules

end
end ZF155.Model
