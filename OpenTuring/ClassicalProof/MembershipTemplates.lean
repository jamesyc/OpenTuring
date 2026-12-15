/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under the Apache License, Version 2.0. See OpenTuring/NOTICE.md.
-/
module

/-! Membership-formula templates shared by named syntax and arithmetic codes.
The caller supplies the constructors; the connective tree and fresh-variable
layout are the same in both representations. -/

@[expose] public section
namespace OpenTuring.ClassicalProof.MembershipTemplates

variable {V : Type u} {F : Type v} [Add V] [OfNat V 1]

abbrev empty (all : V → F → F) (neg : F → F) (mem : V → V → F) (e : V) : F :=
  let z := e + 1
  all z (neg (mem z e))

variable [Max V]

abbrev subset (all : V → F → F) (imp : F → F → F) (mem : V → V → F) (a b : V) : F :=
  let z := max a b + 1
  all z (imp (mem z a) (mem z b))

abbrev singleton (all : V → F → F) (iff : F → F → F) (mem eq : V → V → F)
    (w x : V) : F :=
  let z := max w x + 1
  all z (iff (mem z w) (eq z x))

abbrev pair (all : V → F → F) (iff or : F → F → F) (mem eq : V → V → F)
    (p x y : V) : F :=
  let z := max p (max x y) + 1
  all z (iff (mem z p) (or (eq z x) (eq z y)))

abbrev kuratowskiPair (ex : V → F → F) (and : F → F → F)
    (sing : V → V → F) (pair : V → V → V → F) (p x y : V) : F :=
  let a := max p (max x y) + 1
  let b := a + 1
  ex a (ex b (and (sing a x) (and (pair b x y) (pair p a b))))

abbrev singletonMembership (ex : V → F → F) (and : F → F → F)
    (sing mem : V → V → F) (x y : V) : F :=
  let w := max x y + 1
  ex w (and (sing w x) (mem w y))

end OpenTuring.ClassicalProof.MembershipTemplates
