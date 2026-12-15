module
public import OpenTuring.SetTheory.FiniteCardinal

/-! The uniquely specified empty set, zero cardinal, and natural-cardinal
domain in an extensional membership structure. Existence is deliberately
separate from this neutral definition. -/
@[expose] public section
namespace OpenTuring.SetTheory.FiniteCardinal
open OpenTuring.SetTheory.Arithmetic OpenTuring.SetTheory.Membership
open OpenTuring.Logic.FirstOrder.Internal
variable {V : Type u} {E : V → V → Prop}

theorem NaturalClasses.unique (extensional : Extensional E) {zero a b : V}
    (first : NaturalClasses E zero a) (second : NaturalClasses E zero b) : a = b := by
  have ab := first.induction b second.zero_mem
    (fun n next _ member successor => second.successor_mem n next member successor)
  have ba := second.induction a first.zero_mem
    (fun n next _ member successor => first.successor_mem n next member successor)
  exact extensional a b (fun x => ⟨ab x, ba x⟩)

structure Presentation (E : V → V → Prop) where
  empty : V
  zero : V
  domain : V
  empty_spec : Empty E empty
  zero_spec : Pair E empty empty zero
  natural : NaturalClasses E zero domain

namespace Presentation

theorem unique (extensional : Extensional E) (a b : Presentation E) : a = b := by
  have empty_eq : a.empty = b.empty := extensional _ _
    (fun x => ⟨fun member => (a.empty_spec x member).elim,
      fun member => (b.empty_spec x member).elim⟩)
  have zero_eq : a.zero = b.zero := extensional _ _ (fun x =>
    (a.zero_spec x).trans ((or_congr (Iff.of_eq (congrArg (x = ·) empty_eq))
      (Iff.of_eq (congrArg (x = ·) empty_eq))).trans (b.zero_spec x).symm))
  have domain_eq : a.domain = b.domain :=
    a.natural.unique extensional (zero_eq.symm ▸ b.natural)
  cases a
  cases b
  cases empty_eq
  cases zero_eq
  cases domain_eq
  rfl

end Presentation
end OpenTuring.SetTheory.FiniteCardinal
