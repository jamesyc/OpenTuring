module
import OpenTuring.Logic.Membership.ScopedFormula
import OpenTuring.Logic.Membership.UncheckedSetFormula

open OpenTuring.Logic.Membership

open OpenTuring.Logic.Membership ScopedFormula

example : (every fun x => someSet fun y => mem y x.weaken : ScopedFormula 0).formula =
    .all (.ex (.mem 0 1)) := rfl

#check_failure (someSet fun x => eq (x + 1) x : ScopedFormula 0)

example : (Level.ofNat? 1 1).isNone := rfl

-- The bounded construction emits the historical subset formula, binder for binder.
example : (every fun a => every fun b => eachIn a.weaken fun x =>
    mem x b.weaken : ScopedFormula 0).formula =
    (OpenTuring.Logic.Membership.UncheckedSetFormula.every fun a =>
      OpenTuring.Logic.Membership.UncheckedSetFormula.every fun b =>
        OpenTuring.Logic.Membership.UncheckedSetFormula.subset a b) 0 := rfl

private def usesOuter : ScopedFormula 1 :=
  every fun y => mem y (Level.newest 0).weaken

-- Weakening leaves a bound variable in place and moves the free reference.
example : usesOuter.weaken.formula = .all (.mem 0 2) := rfl

-- Instantiation removes exactly one free slot, including below a quantifier.
example : (usesOuter.weaken.instantiate 0).formula = usesOuter.formula := rfl

-- Closed scoped formulas retain their quantifier semantics on an empty carrier.
example : ¬(someSet fun x => eq x x : Sentence).eval (fun _ _ : Empty => False) Fin.elim0 := by
  rintro ⟨x, _⟩
  exact nomatch x
