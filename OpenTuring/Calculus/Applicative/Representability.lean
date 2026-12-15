module
public import OpenTuring.Calculus.Applicative.Characteristics

/-! Closure of finite characteristic expressions under first-order logical
operations. The output level is arbitrary, while every free-variable level
remains fixed. This interface packages constructions already proved by finite
S/K abstraction; it does not assume comprehension of external predicates.
-/
@[expose] public section

namespace OpenTuring.Calculus.Applicative.Stratified
open Splitting
open OpenTuring.Logic.Membership (pushValue)

structure BooleanContext {A : Type u} (s : Signature A) where
  tester : BooleanTester s.app
  laws : PositiveLaws s Eq
  point : A
  separated : s.app tester.truth point ≠ s.app tester.falsity point

namespace BooleanContext
variable {A : Type u} {s : Signature A}

noncomputable def ofTester (tester : BooleanTester s.app) (laws : PositiveLaws s Eq) :
    BooleanContext s where
  tester := tester
  laws := laws
  point := Classical.choose (BooleanTester.distinguishing_argument tester laws)
  separated := Classical.choose_spec (BooleanTester.distinguishing_argument tester laws)

/-- A predicate has a finite characteristic expression at every output level.
The predicate itself is merely the semantic specification of those expressions. -/
def Representable (ctx : BooleanContext s) (types : Nat → Int)
    (P : (Nat → A) → Prop) : Prop :=
  ∀ level : Int, ∃ expr : Expression s types level, Characteristic ctx.tester P expr

namespace Representable
variable {ctx : BooleanContext s} {types : Nat → Int}
variable {P Q : (Nat → A) → Prop}

theorem of_characteristic {level : Int} {expr : Expression s types level}
    (h : Characteristic ctx.tester P expr) : ctx.Representable types P :=
  fun target => h.relocate ctx.laws ctx.point ctx.separated target

theorem congr (h : ctx.Representable types P) (same : ∀env, P env ↔ Q env) :
    ctx.Representable types Q := by
  intro level
  obtain ⟨expr,correct⟩ := h level
  exact ⟨expr,correct.congr same⟩

theorem truth : ctx.Representable types (fun _ => True) :=
  fun level => ⟨_,Characteristic.true_constant (level := level)⟩

theorem falsity : ctx.Representable types (fun _ => False) :=
  fun level => ⟨_,Characteristic.false_constant (level := level)⟩

theorem equality {level : Int} (x y : Expression s types level) :
    ctx.Representable types (fun env => x.eval env = y.eval env) :=
  of_characteristic (Characteristic.equality ctx.laws x y)

theorem not (h : ctx.Representable types P) : ctx.Representable types (fun env => ¬P env) := by
  intro level
  obtain ⟨expr,correct⟩ := h level
  exact ⟨_,correct.not_characteristic ctx.laws⟩

theorem and (hp : ctx.Representable types P) (hq : ctx.Representable types Q) :
    ctx.Representable types (fun env => P env ∧ Q env) := by
  obtain ⟨left,correctLeft⟩ := hp 0
  obtain ⟨right,correctRight⟩ := hq 0
  exact of_characteristic (correctLeft.and_characteristic ctx.laws correctRight)

theorem or (hp : ctx.Representable types P) (hq : ctx.Representable types Q) :
    ctx.Representable types (fun env => P env ∨ Q env) := by
  classical
  apply (hp.not.and hq.not).not.congr
  intro env
  constructor
  · intro no
    by_cases yes : P env
    · exact .inl yes
    · exact .inr (Classical.byContradiction (fun absent => no ⟨yes,absent⟩))
  · intro either both
    exact either.elim both.1 both.2

theorem imp (hp : ctx.Representable types P) (hq : ctx.Representable types Q) :
    ctx.Representable types (fun env => P env → Q env) := by
  classical
  apply (hp.and hq.not).not.congr
  intro env
  exact ⟨fun no yes => Classical.byContradiction (fun absent => no ⟨yes,absent⟩),
    fun implication both => both.2 (implication both.1)⟩

theorem all {t : Int} {P : (Nat → A) → Prop}
    (h : ctx.Representable (pushValue types t) P) :
    ctx.Representable types (fun env => ∀x, P (pushValue env x)) := by
  obtain ⟨body,correct⟩ := h t
  exact of_characteristic (correct.all_characteristic ctx.laws)

theorem ex {t : Int} {P : (Nat → A) → Prop}
    (h : ctx.Representable (pushValue types t) P) :
    ctx.Representable types (fun env => ∃x, P (pushValue env x)) := by
  classical
  apply h.not.all.not.congr
  intro env
  constructor
  · intro no
    apply Classical.byContradiction
    intro absent
    exact no (fun x yes => absent ⟨x,yes⟩)
  · rintro ⟨x,yes⟩ every
    exact every x yes

end Representable
end BooleanContext
end OpenTuring.Calculus.Applicative.Stratified
