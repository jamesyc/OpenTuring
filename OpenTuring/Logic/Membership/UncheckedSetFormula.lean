module
public import OpenTuring.Logic.Membership

open OpenTuring.Logic.Membership
@[expose] public section

namespace OpenTuring.Logic.Membership

/-- Unchecked builder. Its callers prove that every level is below the
current depth. For construction-time scope guarantees, use `Membership.ScopedFormula`. -/
abbrev UncheckedSetFormula := Nat → Formula

namespace UncheckedSetFormula

def falsity : UncheckedSetFormula := fun _ => .bot
def eq (x y : Nat) : UncheckedSetFormula := fun d => .eq (d - (x + 1)) (d - (y + 1))
def mem (x y : Nat) : UncheckedSetFormula := fun d => .mem (d - (x + 1)) (d - (y + 1))
def both (p q : UncheckedSetFormula) : UncheckedSetFormula := fun d => .and (p d) (q d)
def either (p q : UncheckedSetFormula) : UncheckedSetFormula := fun d => .or (p d) (q d)
def implies (p q : UncheckedSetFormula) : UncheckedSetFormula := fun d => .imp (p d) (q d)
def neg (p : UncheckedSetFormula) : UncheckedSetFormula := implies p falsity
def iff (p q : UncheckedSetFormula) : UncheckedSetFormula := both (implies p q) (implies q p)

def every (body : Nat → UncheckedSetFormula) : UncheckedSetFormula := fun d => .all (body d (d + 1))
def someSet (body : Nat → UncheckedSetFormula) : UncheckedSetFormula := fun d => .ex (body d (d + 1))
def eachIn (domain : Nat) (body : Nat → UncheckedSetFormula) : UncheckedSetFormula :=
  every fun x => implies (mem x domain) (body x)
def someIn (domain : Nat) (body : Nat → UncheckedSetFormula) : UncheckedSetFormula :=
  someSet fun x => both (mem x domain) (body x)

def allOf : List UncheckedSetFormula → UncheckedSetFormula
  | [] => neg falsity
  | p :: ps => both p (allOf ps)

def anyOf : List UncheckedSetFormula → UncheckedSetFormula
  | [] => falsity
  | p :: ps => either p (anyOf ps)

def empty (a : Nat) : UncheckedSetFormula :=
  every fun x => neg (mem x a)

def subset (a b : Nat) : UncheckedSetFormula :=
  eachIn a fun x => mem x b

def successor (a b : Nat) : UncheckedSetFormula :=
  every fun x => iff (mem x b) (either (mem x a) (eq x a))

def numeral : Nat → Nat → UncheckedSetFormula
  | 0, a => empty a
  | n + 1, a => someSet fun b => both (numeral n b) (successor b a)

def unorderedPair (a b p : Nat) : UncheckedSetFormula :=
  every fun x => iff (mem x p) (either (eq x a) (eq x b))

def orderedPair (a b p : Nat) : UncheckedSetFormula :=
  someSet fun singleton => someSet fun double =>
    allOf [unorderedPair a a singleton, unorderedPair a b double, unorderedPair singleton double p]

def graphValue (graph x y : Nat) : UncheckedSetFormula :=
  someIn graph fun p => orderedPair x y p

def functionOn (graph domain : Nat) : UncheckedSetFormula :=
  both
    (eachIn graph fun p => someIn domain fun x => someSet fun y => orderedPair x y p)
    (eachIn domain fun x => someSet fun y =>
      both (graphValue graph x y) (every fun z => implies (graphValue graph x z) (eq z y)))

def functionInto (graph domain codomain : Nat) : UncheckedSetFormula :=
  both (functionOn graph domain)
    (eachIn domain fun x => every fun y => implies (graphValue graph x y) (mem y codomain))

def inductiveSet (a : Nat) : UncheckedSetFormula :=
  both (someIn a empty) (eachIn a fun x => someIn a (successor x))

def omegaSet (w : Nat) : UncheckedSetFormula :=
  both (inductiveSet w) (every fun a => implies (inductiveSet a) (subset w a))

def transitive (a : Nat) : UncheckedSetFormula :=
  eachIn a fun x => subset x a

def ordinal (a : Nat) : UncheckedSetFormula :=
  both (transitive a) (eachIn a transitive)

/-- The cumulative hierarchy equation, starting graphValue the empty set.
At stage `b`, a set is present exactly when it is a subset of an earlier stage. -/
def hierarchy (graph domain : Nat) : UncheckedSetFormula :=
  both (functionOn graph domain)
    (eachIn domain fun b => every fun stage => implies (graphValue graph b stage)
      (every fun x => iff (mem x stage)
        (someIn b fun a => someSet fun earlier => both (graphValue graph a earlier) (subset x earlier))))

def rank (height stage : Nat) : UncheckedSetFormula :=
  both (ordinal height)
    (someSet fun domain => someSet fun graph =>
      allOf [successor height domain, hierarchy graph domain, graphValue graph height stage])

end UncheckedSetFormula



open UncheckedSetFormula in
/-- Every set of nonempty sets has a choice function. -/
def choiceAxiom : Formula :=
  (every fun family =>
    implies (eachIn family fun x => someIn x fun y => eq y y)
      (someSet fun f =>
        both (functionOn f family)
          (eachIn family fun x => every fun y => implies (graphValue f x y) (mem y x)))) 0

theorem choice_closed : Closed choiceAxiom :=
  (checkBound_sound _ _).mp (by decide +kernel)


end OpenTuring.Logic.Membership
