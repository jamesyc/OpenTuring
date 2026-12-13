module
public import OpenTuring.Calculus.CGB2.Semantics.Freshness
public import Foundation.FirstOrder.SetTheory.Basic.Model
@[expose] public section

namespace OpenTuring.Calculus.CGB2.Semantics
open Primitive FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

/-- Primitive formulas preserve definability under definable assignments.
The assignment may have any finite arity, so quantifiers reuse this same rule. -/
theorem eval_definable {V : Type*} [SetStructure V] (p : Primitive.Formula) {k : Nat}
    (s : Nat → (Fin k → V) → V)
    (hs : ∀ i, Language.DefinableFunction (L := ℒₛₑₜ) (s i)) :
    Language.Definable (L := ℒₛₑₜ)
      (fun v => p.eval (fun x y : V => x ∈ y) (fun x y => x ≠ y) (fun i => s i v)) := by
  induction p generalizing k with
  | F => exact Language.Definable.const False
  | N i j => exact (Language.DefinableRel.comp (P := Membership.mem) (hs j) (hs i)).not
  | E i j => exact (Language.DefinableRel.comp (P := Eq) (hs i) (hs j)).not
  | I p q hp hq => exact (hp s hs).imp (hq s hs)
  | Q i p ih =>
    apply Language.Definable.all
    apply ih
    intro j
    by_cases h : j = i
    · subst j
      simpa only [OpenTuring.Store.set, ite_true] using
        (Language.DefinableFunction.projection (L := ℒₛₑₜ) (M := V) (k := k+1) 0)
    · change Language.DefinableFunction (L := ℒₛₑₜ)
        (fun v : Fin (k+1) → V => OpenTuring.Store.set (fun j => s j (fun l => v l.succ)) i (v 0) j)
      simp only [OpenTuring.Store.set, h, ite_false]
      exact Language.DefinableFunction.substitution (hs j)
        (fun l => Language.DefinableFunction.projection l.succ)

theorem holds_relation_definable {V : Type*} [SetStructure V]
    (a d h : Nat) (s : Nat → V) :
    ℒₛₑₜ-relation (fun u v => Holds (fun x y : V => x ∈ y)
      (OpenTuring.Store.set (OpenTuring.Store.set s d u) h v) a) := by
  apply eval_definable (decode a)
  intro j
  by_cases hjh : j = h
  · subst j
    simpa only [OpenTuring.Store.set, ite_true] using
      (Language.DefinableFunction.projection (L := ℒₛₑₜ) (M := V) (k := 2) 1)
  · by_cases hjd : j = d
    · subst j
      simpa only [OpenTuring.Store.set, hjh, ite_false, ite_true] using
        (Language.DefinableFunction.projection (L := ℒₛₑₜ) (M := V) (k := 2) 0)
    · simpa only [OpenTuring.Store.set, hjh, hjd, ite_false] using
        (Language.DefinableFunction.const (L := ℒₛₑₜ) (k := 2) (s j))

end OpenTuring.Calculus.CGB2.Semantics
