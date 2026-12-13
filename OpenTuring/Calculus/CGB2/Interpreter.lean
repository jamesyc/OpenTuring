/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import OpenTuring.Calculus.CGB2.AxiomPrefix

/-! The CGB2 command language and its one-step interpreter over an explicit
algebra of values. No ambient arithmetic theory is assumed. Native finite runs
and model-internal coded traces are separate clients of this interpreter. -/
@[expose] public section
namespace OpenTuring.Calculus.CGB2

/-- Working formula, stack, depth, and hypothesis registers. -/
structure Memory (Value : Type u) where
  t : Value
  w : Value
  d : Value
  h : Value
  deriving DecidableEq, Repr

/-- Candidate index, residual proof word, and working memory. -/
structure EnumeratorState (Value : Type u) where
  np : Value
  pl : Value
  mem : Memory Value
  deriving DecidableEq, Repr

inductive Command (Value : Type u)
  | shift
  | mp (increment : Value)
  | ax (parameter depthIncrement hypothesisIncrement : Value)
  deriving DecidableEq, Repr

/-- Operations needed by the interpreter. Algebraic laws belong to the
client's correctness proofs; they are not prerequisites for one-step execution.
Equality is supplied explicitly, so multiple interpretations of a carrier can
coexist without competing typeclass instances. -/
structure Operations (Value : Type u) where
  decEq : DecidableEq Value
  zero : Value
  one : Value
  two : Value
  add : Value → Value → Value
  sub : Value → Value → Value
  succ : Value → Value
  pair : Value → Value → Value
  first : Value → Value
  second : Value → Value
  implication : Value → Value → Value
  universal : Value → Value → Value
  axiom7 : Value → Value → Value → Value → Value
  axiom2 : Value → Value → Value
  axiom5 : Value → Value → Value → Value
  axiom16 : Value → Value → Value → Value
  axiomG : Value → Value → Value → Value

variable {Value : Type u}

/-- Decode a command and its residual word. AX stores its increments in
reverse order in the nested pair. -/
def decodeStep (ops : Operations Value) (code : Value) : Command Value × Value :=
  letI := ops.decEq
  let tag := ops.first code
  let rest := ops.second code
  if tag = ops.zero then (.shift, rest)
  else if tag = ops.one then (.mp (ops.first rest), ops.second rest)
  else (.ax (ops.sub tag ops.two) (ops.first (ops.second rest)) (ops.first rest),
    ops.second (ops.second rest))

/-- Insert the selected axioms without changing depth or hypothesis. -/
def prepare (ops : Operations Value) (axioms : AxiomPrefix Value) (m : Memory Value) : Memory Value :=
  let prepared := axioms.prepend ops.pair m.t m.w
  ⟨prepared.1, prepared.2, m.d, m.h⟩

@[simp] theorem prepare_empty (ops : Operations Value) (m : Memory Value) :
    prepare ops ⟨[]⟩ m = m := rfl

@[simp] theorem prepare_pair (ops : Operations Value) (axioms : AxiomPrefix Value) (m : Memory Value) :
    ops.pair (prepare ops axioms m).t (prepare ops axioms m).w =
      axioms.entries.foldr ops.pair (ops.pair m.t m.w) :=
  axioms.pair_prepend ops.pair m.t m.w

/-- The register permutation performed by a nonhalting SHIFT. -/
def shiftMemory (ops : Operations Value) (m : Memory Value) : Memory Value :=
  ⟨m.h, ops.second m.w, m.d, ops.first m.w⟩

/-- Externally finite repetition of the SHIFT register permutation. -/
def shiftMemoryRep (ops : Operations Value) : Nat → Memory Value → Memory Value
  | 0, m => m
  | n + 1, m => shiftMemoryRep ops n (shiftMemory ops m)

/-- A finite sequence of SHIFTs skips exactly the chosen stack prefix.
Only the pair projection laws are used; no arithmetic axioms are assumed. -/
theorem shiftMemoryRep_prefix (ops : Operations Value)
    (first_pair : ∀ x y, ops.first (ops.pair x y) = x)
    (second_pair : ∀ x y, ops.second (ops.pair x y) = y)
    (xs : List Value) (t h x y w d : Value) :
    shiftMemoryRep ops (xs.length + 2)
      ⟨t, (xs ++ [x, y]).foldr ops.pair w, d, h⟩ = ⟨x, w, d, y⟩ := by
  induction xs generalizing t h with
  | nil => simp [shiftMemoryRep, shiftMemory, first_pair, second_pair]
  | cons p ps ih =>
    simpa only [List.length_cons, Nat.add_right_comm, List.cons_append,
      List.foldr_cons, shiftMemoryRep, shiftMemory, first_pair, second_pair] using ih h p

/-- AX's total register result, including the caller-selected finite axioms. -/
def axOutput (ops : Operations Value) (axioms : AxiomPrefix Value)
    (a x y : Value) (m : Memory Value) : Memory Value :=
  letI := ops.decEq
  let d2 := ops.add m.d x
  let h2 := ops.add m.h y
  ⟨if a ≠ d2 ∧ a ≠ h2 then ops.axiomG a d2 h2 else ops.zero,
    ([ops.axiom16 a d2 h2, ops.axiom5 a d2 h2, ops.axiom2 d2 h2,
      ops.axiom7 a d2 h2 m.d, ops.universal m.d m.h] ++ axioms.entries ++ [m.t]).foldr ops.pair m.w,
    ops.zero, ops.zero⟩

/-- Execute one command, inserting the axioms exactly at AX commands.
The empty prefix is the base calculus; it uses this same implementation. -/
def stepCommand (ops : Operations Value) (axioms : AxiomPrefix Value)
    (cmd : Command Value) (m : Memory Value) : Option (Memory Value) :=
  letI := ops.decEq
  match cmd with
  | .shift =>
    if ops.add m.t m.h = ops.one then none
    else some (shiftMemory ops m)
  | .mp x =>
    let d' := ops.add m.d x
    if m.h = ops.implication m.t d' then
      some ⟨d', ops.pair ops.zero m.w, d', ops.zero⟩
    else some ⟨ops.zero, m.w, d', ops.zero⟩
  | .ax a x y => some (axOutput ops axioms a x y m)

@[simp] theorem stepCommand_ax (ops : Operations Value) (axioms : AxiomPrefix Value)
    (a x y : Value) (m : Memory Value) :
    stepCommand ops axioms (.ax a x y) m = some (axOutput ops axioms a x y m) := rfl

/-- Executing AX after prefix insertion agrees with the empty-prefix
interpreter on the prepared memory. This is an algebraic interface law, so
clients need not unfold stack encodings to transport command proofs. -/
theorem stepCommand_ax_prepare (ops : Operations Value) (axioms : AxiomPrefix Value)
    (a x y : Value) (m : Memory Value) :
    stepCommand ops axioms (.ax a x y) m =
      stepCommand ops ⟨[]⟩ (.ax a x y) (prepare ops axioms m) := by
  simp only [stepCommand, axOutput, prepare, List.foldr_append, List.foldr_cons, List.foldr_nil, AxiomPrefix.pair_prepend]
  rfl

/-- Consume the extra AX operand exactly when its updated depth equals
the command parameter. This operation does not execute the command again. -/
def parsedOutput (ops : Operations Value) (cmd : Command Value) (tail : Value)
    (m out : Memory Value) : Value × Memory Value :=
  letI := ops.decEq
  match cmd with
  | .ax a x _ =>
    if a = ops.add m.d x then
      (ops.second tail, ⟨ops.zero, out.w, ops.first tail, ops.zero⟩)
    else (tail, out)
  | _ => (tail, out)

def stepWord (ops : Operations Value) (axioms : AxiomPrefix Value) (code : Value)
    (m : Memory Value) : Option (Value × Memory Value) :=
  let decoded := decodeStep ops code
  (stepCommand ops axioms decoded.1 m).map (parsedOutput ops decoded.1 decoded.2 m)

/-- Halting depends only on SHIFT's tag and two registers. It is independent
of the inserted axioms and all formula-code operations. -/
theorem stepWord_none_iff (ops : Operations Value) (axioms : AxiomPrefix Value)
    (code : Value) (m : Memory Value) :
    stepWord ops axioms code m = none ↔
      ops.first code = ops.zero ∧ ops.add m.t m.h = ops.one := by
  letI := ops.decEq
  unfold stepWord
  simp only [Option.map_eq_none_iff]
  by_cases shift : ops.first code = ops.zero
  · simp only [decodeStep, stepCommand, shift, true_and, ↓reduceIte]
    by_cases halt : ops.add m.t m.h = ops.one <;> simp [halt]
  · by_cases mp : ops.first code = ops.one
    · simp only [decodeStep, ite_eq_left mp, stepCommand, shift, false_and, ↓reduceIte]
      split <;> simp
    · simp only [decodeStep, ite_eq_right mp, stepCommand, shift,
        false_and, ↓reduceIte, Option.some_ne_none]

/-- Prefix insertion is irrelevant to SHIFT and MP. On AX it is exactly
base execution from the prepared memory. This law is independent of PA. -/
theorem stepWord_dispatch (ops : Operations Value) (axioms : AxiomPrefix Value)
    (code : Value) (m : Memory Value) :
    stepWord ops axioms code m =
      (letI := ops.decEq
       if ops.first code = ops.zero ∨ ops.first code = ops.one
       then stepWord ops ⟨[]⟩ code m
       else stepWord ops ⟨[]⟩ code (prepare ops axioms m)) := by
  letI := ops.decEq
  by_cases shift : ops.first code = ops.zero
  · simp [stepWord, decodeStep, shift, stepCommand]
  · by_cases mp : ops.first code = ops.one
    · have different : ops.one ≠ ops.zero := fun equal => shift (mp.trans equal)
      simp [stepWord, decodeStep, mp, different, stepCommand]
    · simp only [shift, mp, false_or, ↓reduceIte]
      simp [stepWord, decodeStep, shift, mp, stepCommand, axOutput, parsedOutput,
        prepare, AxiomPrefix.pair_prepend]
      rfl

/-- Select the next candidate or continue the current residual word. -/
def stepEnumerator (ops : Operations Value) (axioms : AxiomPrefix Value)
    (st : EnumeratorState Value) : Option (EnumeratorState Value) :=
  letI := ops.decEq
  (stepWord ops axioms (if st.pl = ops.zero then ops.pair ops.zero st.np
      else ops.sub st.pl ops.one) st.mem).map
    (fun result => ⟨if st.pl = ops.zero then ops.succ st.np else st.np, result.1, result.2⟩)

def initialState (ops : Operations Value) : EnumeratorState Value :=
  ⟨ops.two, ops.zero, ⟨ops.zero, ops.zero, ops.zero, ops.zero⟩⟩

def wrapCommand (ops : Operations Value) : Command Value → Value → Value
  | .shift, tail => ops.pair ops.zero tail
  | .mp x, tail => ops.pair ops.one (ops.pair x tail)
  | .ax a x y, tail => ops.pair (ops.add a ops.two) (ops.pair y (ops.pair x tail))

def consCommand (ops : Operations Value) (cmd : Command Value) (tail : Value) : Value :=
  ops.succ (wrapCommand ops cmd tail)

/-- Encode an externally finite run of SHIFT commands before a supplied tail. -/
def shiftWord (ops : Operations Value) : Nat → Value → Value
  | 0, tail => tail
  | n + 1, tail => consCommand ops .shift (shiftWord ops n tail)

/-- Encode an external finite word. Internal traces with model-valued lengths
are a separate construction; this function does not impose standard finiteness
on those traces. -/
def encodeWordAt (ops : Operations Value) (d : Value) : List (Command Value) → Value
  | [] => ops.zero
  | .shift :: cs => consCommand ops .shift (encodeWordAt ops d cs)
  | .mp x :: cs => consCommand ops (.mp x) (encodeWordAt ops (ops.add d x) cs)
  | .ax a x y :: cs =>
    letI := ops.decEq
    consCommand ops (.ax a x y)
      (if a = ops.add d x then ops.pair ops.zero (encodeWordAt ops ops.zero cs)
       else encodeWordAt ops ops.zero cs)

end OpenTuring.Calculus.CGB2
