/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under the Apache License, Version 2.0. See OpenTuring/NOTICE.md.
-/
module
public import OpenTuring.Arithmetic.Model.PA.Coding
public import OpenTuring.Calculus.CGB2.Interpreter

/-! Model-valued formula codes, the interpreter algebra, and register codecs.
Certificate soundness and coded-run proofs are deliberately separate clients. -/
@[expose] public section
namespace OpenTuring.Arithmetic.Model
open OpenTuring.Calculus.CGB2
open _root_.FirstOrder _root_.FirstOrder.Language

noncomputable def cFA (A : Type*) [L_arith.Structure A] : A := ofNatA A 2

noncomputable def cIA (A : Type*) [L_arith.Structure A] (a b : A) : A :=
  addA A (mulA A (ofNatA A 4) (pairC A a b)) (ofNatA A 4)

noncomputable def cQA (A : Type*) [L_arith.Structure A] (x a : A) : A :=
  addA A (mulA A (ofNatA A 4) (pairC A a x)) (ofNatA A 5)

noncomputable def cMA (A : Type*) [L_arith.Structure A] (x y : A) : A :=
  addA A (mulA A (ofNatA A 4) (pairC A x y)) (ofNatA A 6)

noncomputable def cEA (A : Type*) [L_arith.Structure A] (x y : A) : A :=
  addA A (mulA A (ofNatA A 4) (pairC A x y)) (ofNatA A 7)

noncomputable def cAxA16A (A : Type*) [L_arith.Structure A] (a d h : A) : A :=
  cIA A (cQA A h (cIA A (cIA A (cQA A h a) (cFA A)) d))
    (cIA A (cIA A (cQA A h d) (cFA A)) a)

noncomputable def cAxA5'A (A : Type*) [L_arith.Structure A] (a d h : A) : A :=
  cIA A (cQA A d (cQA A a h)) (cQA A a (cQA A d h))

noncomputable def cAxA2A (A : Type*) [L_arith.Structure A] (d h : A) : A :=
  cIA A (cQA A h (cEA A d h)) (cFA A)

noncomputable def cAxA7A (A : Type*) [L_arith.Structure A] (a d h u : A) : A :=
  cIA A (cIA A (cIA A a u) d) (cIA A (cIA A d a) (cIA A h a))

noncomputable def cVMQA (A : Type*) [L_arith.Structure A] (a d h : A) : A :=
  cIA A (cMA A d h) (cQA A a (cMA A d h))

noncomputable def cA34QA (A : Type*) [L_arith.Structure A] (a d h : A) : A :=
  cIA A (cIA A (cQA A a (cIA A (cMA A a h) (cMA A a d)))
    (cIA A (cQA A a (cIA A (cMA A h a) (cMA A d a))) (cFA A))) (cEA A d h)

noncomputable def cHBA (A : Type*) [L_arith.Structure A] (a h : A) : A :=
  cQA A h (cIA A a (cIA A (cQA A h (cIA A a (cMA A a h))) (cFA A)))

noncomputable def cSubQA (A : Type*) [L_arith.Structure A] (a d h : A) : A :=
  cQA A a (cIA A (cMA A h a) (cMA A d a))

noncomputable def cHSA (A : Type*) [L_arith.Structure A] (a d h : A) : A :=
  cQA A d (cIA A a (cIA A (cQA A d (cIA A (cSubQA A a d h) (cHBA A a h))) (cFA A)))

noncomputable def cHPA (A : Type*) [L_arith.Structure A] (a d h : A) : A :=
  cQA A h (cIA A (cHSA A a d h) (cMA A a h))

noncomputable def cCoreQA (A : Type*) [L_arith.Structure A] (a d h : A) : A :=
  cQA A a (cIA A (cHBA A a h) (cIA A (cHPA A a d h) (cFA A)))

noncomputable def cAxGA (A : Type*) [L_arith.Structure A] (a d h : A) : A :=
  cIA A (cIA A (cVMQA A a d h) (cIA A (cA34QA A a d h) (cCoreQA A a d h))) (cFA A)

noncomputable def cISwA (A : Type*) [L_arith.Structure A] (a b : A) : A :=
  addA A (mulA A (ofNatA A 4) (pairC A b a)) (ofNatA A 4)

noncomputable def cQSwA (A : Type*) [L_arith.Structure A] (x a : A) : A :=
  addA A (mulA A (ofNatA A 4) (pairC A x a)) (ofNatA A 5)

noncomputable def cMSwA (A : Type*) [L_arith.Structure A] (x y : A) : A :=
  addA A (mulA A (ofNatA A 4) (pairC A y x)) (ofNatA A 6)

noncomputable def cESwA (A : Type*) [L_arith.Structure A] (x y : A) : A :=
  addA A (mulA A (ofNatA A 4) (pairC A y x)) (ofNatA A 7)

noncomputable def cAxA16SwA (A : Type*) [L_arith.Structure A] (a d h : A) : A :=
  cISwA A (cQSwA A h (cISwA A (cISwA A (cQSwA A h a) (cFA A)) d))
    (cISwA A (cISwA A (cQSwA A h d) (cFA A)) a)

noncomputable def cAxA5'SwA (A : Type*) [L_arith.Structure A] (a d h : A) : A :=
  cISwA A (cQSwA A d (cQSwA A a h)) (cQSwA A a (cQSwA A d h))

noncomputable def cAxA2SwA (A : Type*) [L_arith.Structure A] (d h : A) : A :=
  cISwA A (cQSwA A h (cESwA A d h)) (cFA A)

noncomputable def cAxA7SwA (A : Type*) [L_arith.Structure A] (a d h u : A) : A :=
  cISwA A (cISwA A (cISwA A a u) d) (cISwA A (cISwA A d a) (cISwA A h a))

noncomputable def cVMQSwA (A : Type*) [L_arith.Structure A] (a d h : A) : A :=
  cISwA A (cMSwA A d h) (cQSwA A a (cMSwA A d h))

noncomputable def cA34QSwA (A : Type*) [L_arith.Structure A] (a d h : A) : A :=
  cISwA A (cISwA A (cQSwA A a (cISwA A (cMSwA A a h) (cMSwA A a d)))
    (cISwA A (cQSwA A a (cISwA A (cMSwA A h a) (cMSwA A d a))) (cFA A))) (cESwA A d h)

noncomputable def cHBSwA (A : Type*) [L_arith.Structure A] (a h : A) : A :=
  cQSwA A h (cISwA A a (cISwA A (cQSwA A h (cISwA A a (cMSwA A a h))) (cFA A)))

noncomputable def cSubQSwA (A : Type*) [L_arith.Structure A] (a d h : A) : A :=
  cQSwA A a (cISwA A (cMSwA A h a) (cMSwA A d a))

noncomputable def cHSSwA (A : Type*) [L_arith.Structure A] (a d h : A) : A :=
  cQSwA A d (cISwA A a (cISwA A (cQSwA A d (cISwA A (cSubQSwA A a d h) (cHBSwA A a h))) (cFA A)))

noncomputable def cHPSwA (A : Type*) [L_arith.Structure A] (a d h : A) : A :=
  cQSwA A h (cISwA A (cHSSwA A a d h) (cMSwA A a h))

noncomputable def cCoreQSwA (A : Type*) [L_arith.Structure A] (a d h : A) : A :=
  cQSwA A a (cISwA A (cHBSwA A a h) (cISwA A (cHPSwA A a d h) (cFA A)))

noncomputable def cAxGSwA (A : Type*) [L_arith.Structure A] (a d h : A) : A :=
  cISwA A (cISwA A (cVMQSwA A a d h) (cISwA A (cA34QSwA A a d h) (cCoreQSwA A a d h))) (cFA A)

/-- Interpret the shared CGB2 machine inside an arithmetic structure.
No PA satisfaction proof is needed to define its one-step behavior. -/
noncomputable abbrev arithmeticOperations (A : Type*) [L_arith.Structure A] : Operations A where
  decEq := Classical.typeDecidableEq A
  zero := zeroA A
  one := ofNatA A 1
  two := ofNatA A 2
  add := addA A
  sub := subA A
  succ := succA A
  pair := pairC A
  first := fstC A
  second := sndC A
  implication := cISwA A
  universal := cQSwA A
  axiom7 := cAxA7SwA A
  axiom2 := cAxA2SwA A
  axiom5 := cAxA5'SwA A
  axiom16 := cAxA16SwA A
  axiomG := cAxGSwA A

/-- Encode `Memory A` into `A` using nested `cPairA`. -/
noncomputable def encodeMemory (A : Type*) [L_arith.Structure A] (m : Memory A) : A :=
  cPairA A m.t (cPairA A m.w (cPairA A m.d m.h))

noncomputable def decodeMemory (A : Type*) [L_arith.Structure A] (z : A) : Memory A :=
  ⟨cFstA A z, cFstA A (cSndA A z), cFstA A (cSndA A (cSndA A z)), cSndA A (cSndA A (cSndA A z))⟩

/-- Encode `EnumeratorState A` into `A` using nested `cPairA`. -/
noncomputable def encodeEnumeratorState (A : Type*) [L_arith.Structure A] (st : EnumeratorState A) : A :=
  cPairA A st.np (cPairA A st.pl (encodeMemory A st.mem))

noncomputable def decodeEnumeratorState (A : Type*) [L_arith.Structure A] (z : A) : EnumeratorState A :=
  ⟨cFstA A z, cFstA A (cSndA A z), decodeMemory A (cSndA A (cSndA A z))⟩

end OpenTuring.Arithmetic.Model
