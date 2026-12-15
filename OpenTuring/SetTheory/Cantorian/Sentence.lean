module
public import OpenTuring.SetTheory.Cantorian.Basic

/-! A closed membership-language sentence for the full Cantorian-sets axiom.
Scope and interpretation are proved without selecting any base set theory. -/
@[expose] public section

namespace OpenTuring.SetTheory.Cantorian
open OpenTuring.Logic.Membership
open OpenTuring.SetTheory.Membership

namespace Syntax
open UncheckedSetFormula

/-- `b` contains exactly the singleton sets of elements of `a`. -/
def singletonImage (a b : Nat) : UncheckedSetFormula :=
  every fun y => iff (mem y b)
    (someIn a fun x => unorderedPair x x y)

/-- `f` has exactly the pairs `(x,{x})` for `x` in `a`. -/
def singletonGraph (a f : Nat) : UncheckedSetFormula :=
  every fun p => iff (mem p f)
    (someIn a fun x => someSet fun y =>
      both (unorderedPair x x y) (orderedPair x y p))

def cantorian (a : Nat) : UncheckedSetFormula :=
  someSet fun image => both (singletonImage a image)
    (someSet fun f => GraphFormula.bijection f a image)

def stronglyCantorian (a : Nat) : UncheckedSetFormula :=
  someSet fun f => singletonGraph a f

def sentence : UncheckedSetFormula :=
  every fun a => implies (cantorian a) (stronglyCantorian a)

theorem scope_singletonImage {d a b : Nat} (ha : a < d) (hb : b < d) :
    Scoped d (singletonImage a b) := by
  simp (disch := omega) only [singletonImage, scope_every, scope_iff, scope_mem,
    scope_someIn, scope_pair, and_self]

theorem scope_singletonGraph {d a f : Nat} (ha : a < d) (hf : f < d) :
    Scoped d (singletonGraph a f) := by
  simp (disch := omega) only [singletonGraph, scope_every, scope_iff, scope_mem,
    scope_someIn, scope_someSet, scope_both, scope_pair, scope_orderedPair, and_self]

theorem scope_cantorian {d a : Nat} (ha : a < d) : Scoped d (cantorian a) := by
  simp (disch := omega) only [cantorian, scope_someSet, scope_both,
    scope_singletonImage, GraphFormula.scope_bijection, and_self]

theorem scope_stronglyCantorian {d a : Nat} (ha : a < d) :
    Scoped d (stronglyCantorian a) := by
  simp (disch := omega) only [stronglyCantorian, scope_someSet, scope_singletonGraph]

theorem scope_sentence (d : Nat) : Scoped d sentence := by
  simp (disch := omega) only [sentence, scope_every, scope_impl, scope_cantorian,
    scope_stronglyCantorian, and_self]


variable {V : Type u} {E : V → V → Prop}
open UncheckedSetFormula
variable {d : Nat} {env : Nat → V} {default : V}

theorem holds_singletonImage {a b : Nat} (ha : a < d) (hb : b < d) :
    holds E (singletonImage a b) d env default ↔ SingletonImage E (env a) (env b) := by
  simp (disch := omega) only [singletonImage, holds_every, holds_iff, holds_mem,
    holds_someIn, holds_unorderedPair, OpenTuring.Store.get_set,
    OpenTuring.Store.get_set_other, SingletonImage]

theorem holds_singletonGraph {a f : Nat} (ha : a < d) (hf : f < d) :
    holds E (singletonGraph a f) d env default ↔ SingletonGraph E (env a) (env f) := by
  simp (disch := omega) only [singletonGraph, holds_every, holds_iff, holds_mem,
    holds_someIn, holds_someSet, holds_both, holds_unorderedPair, holds_orderedPair,
    OpenTuring.Store.get_set, OpenTuring.Store.get_set_other, SingletonGraph]

theorem holds_cantorian {a : Nat} (ha : a < d) :
    holds E (cantorian a) d env default ↔ IsCantorian E (env a) := by
  simp (disch := omega) only [cantorian, holds_someSet, holds_both,
    holds_singletonImage, GraphFormula.holds_bijection, OpenTuring.Store.get_set,
    OpenTuring.Store.get_set_other, IsCantorian]

theorem holds_stronglyCantorian {a : Nat} (ha : a < d) :
    holds E (stronglyCantorian a) d env default ↔ IsStronglyCantorian E (env a) := by
  simp (disch := omega) only [stronglyCantorian, holds_someSet, holds_singletonGraph,
    OpenTuring.Store.get_set, OpenTuring.Store.get_set_other, IsStronglyCantorian]

theorem holds_sentence : holds E sentence d env default ↔ Axiom E := by
  simp (disch := omega) only [sentence, holds_every, holds_implies, holds_cantorian,
    holds_stronglyCantorian, OpenTuring.Store.get_set, Axiom]

end Syntax

/-- Every Cantorian set is strongly Cantorian, with empty free-variable scope. -/
def axiomSentence : Sentence := ⟨Syntax.sentence 0, Syntax.scope_sentence 0⟩

theorem eval_axiomSentence {V : Type u} {E : V → V → Prop} (s : Nat → V) :
    eval E axiomSentence.formula s ↔ Axiom E :=
  (UncheckedSetFormula.eval_levels (E := E) (d := 0) (env := s) (default := s 0)
    Syntax.sentence axiomSentence.bound).trans Syntax.holds_sentence

end OpenTuring.SetTheory.Cantorian
