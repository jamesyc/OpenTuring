module
public import OpenTuring.Theory.NF.FiniteAxioms.Syntax
public import OpenTuring.FirstOrder.TermInterpretation
public import Foundation.FirstOrder.Arithmetic.Basic

/-! The fixed polynomial coding used by finite satisfaction for WK40.
These values are semantic term and atom numbers, distinct from Foundation's
syntax quotation codes. The constant has value zero; the thirty-two binary
constructors are the explicit polynomial templates below. -/
@[expose] public section
namespace OpenTuring.Theory.NF.FiniteAxioms.Numerical
open FFL FFL.FirstOrder
open OpenTuring.FirstOrder
open scoped FFL.FirstOrder.Arithmetic

def zeroTerm {ξ : Type u} {n : Nat} : ArithmeticSemiterm ξ n := .func .zero ![]
def oneTerm {ξ : Type u} {n : Nat} : ArithmeticSemiterm ξ n := .func .one ![]
def addTerm {ξ : Type u} {n : Nat} (x y : ArithmeticSemiterm ξ n) : ArithmeticSemiterm ξ n :=
  .func .add ![x,y]
def mulTerm {ξ : Type u} {n : Nat} (x y : ArithmeticSemiterm ξ n) : ArithmeticSemiterm ξ n :=
  .func .mul ![x,y]

def pairTerm {ξ : Type u} {n : Nat} (x y : ArithmeticSemiterm ξ n) : ArithmeticSemiterm ξ n :=
  addTerm (mulTerm (addTerm x y) (addTerm x y)) x

def binaryTerm {ξ : Type u} {n : Nat} (tag : Fin 32)
    (x y : ArithmeticSemiterm ξ n) : ArithmeticSemiterm ξ n :=
  addTerm (pairTerm (tag.val : ArithmeticSemiterm ξ n) (pairTerm x y)) oneTerm

def terms : TermInterpretation language ℒₒᵣ where
  function {_} symbol := match symbol with
    | .zero => zeroTerm
    | .binary tag => binaryTerm tag #0 #1

def atomTerm {ξ : Type u} {n k : Nat} (symbol : RelationSymbol k)
    (arguments : Fin k → Semiterm language ξ n) : ArithmeticSemiterm ξ n :=
  match symbol with
  | .equal => addTerm (mulTerm (addTerm oneTerm oneTerm)
      (pairTerm (terms.translate (arguments 0)) (terms.translate (arguments 1)))) oneTerm
  | .member => mulTerm (addTerm oneTerm oneTerm)
      (pairTerm (terms.translate (arguments 0)) (terms.translate (arguments 1)))

/-- Unchecked: quantifier subtrees contribute no atoms. Use `atoms?` for
arbitrary input; this traversal is intended for open formulas only. -/
def atoms {ξ : Type u} {n : Nat} : Semiformula language ξ n → List (ArithmeticSemiterm ξ n)
  | .rel symbol arguments | .nrel symbol arguments => [atomTerm symbol arguments]
  | ⊤ | ⊥ => []
  | first ⋏ second | first ⋎ second => atoms first ++ atoms second
  | ∀¹ _ | ∃¹ _ => []

def quantifierFree {L : Language} {ξ : Type u} {n : Nat} : Semiformula L ξ n → Bool
  | .rel _ _ | .nrel _ _ | ⊤ | ⊥ => true
  | first ⋏ second | first ⋎ second => quantifierFree first && quantifierFree second
  | ∀¹ _ | ∃¹ _ => false

theorem quantifierFree_iff_open {L : Language} {ξ : Type u} {n : Nat} (p : Semiformula L ξ n) :
    quantifierFree p = true ↔ p.Open := by
  induction p using Semiformula.rec' <;> simp_all [quantifierFree]

theorem clause_quantifierFree (clause : Clause) : quantifierFree (Syntax.body clause) = true :=
  (quantifierFree_iff_open _).mpr (Syntax.body_open clause)

/-- Check the entire source formula before invoking an open-matrix reader. -/
def readOpen? {L : Language} {ξ : Type u} {n : Nat} {β : Type v}
    (read : Semiformula L ξ n → β) (p : Semiformula L ξ n) : Option β :=
  if quantifierFree p then some (read p) else none

theorem readOpen?_of_open {L : Language} {ξ : Type u} {n : Nat} {β : Type v}
    (read : Semiformula L ξ n → β) {p : Semiformula L ξ n} (h : p.Open) :
    readOpen? read p = some (read p) :=
  ite_eq_left ((quantifierFree_iff_open p).mpr h)

theorem readOpen?_eq_none {L : Language} {ξ : Type u} {n : Nat} {β : Type v}
    (read : Semiformula L ξ n → β) (p : Semiformula L ξ n) :
    readOpen? read p = none ↔ ¬p.Open := by
  simp [readOpen?, quantifierFree_iff_open]

abbrev atoms? {ξ : Type u} {n : Nat} (p : Semiformula language ξ n) :=
  readOpen? atoms p

/-- Both the body and all extra guards are open (`Syntax.body_open`,
`Syntax.extraGuards_open`). Keep source order and repeated atoms. -/
def support (clause : Clause) : List (ArithmeticSemiterm Empty 4) :=
  atoms (Syntax.body clause) ++ (Syntax.extraGuards clause).flatMap atoms

/-- Checking the body and each guard separately recovers the exact support
list, including order and multiplicity, without a fallback at any quantifier. -/
theorem support_checked (c : Clause) :
    ((Syntax.body c :: Syntax.extraGuards c).mapM atoms?).map List.flatten = some (support c) := by
  have checked (ps : List Syntax.Body) (h : ∀ p ∈ ps, p.Open) :
      ps.mapM atoms? = some (ps.map atoms) := by
    induction ps with
    | nil => rfl
    | cons p ps ih =>
      simp only [List.forall_mem_cons] at h
      rw [List.mapM_cons, show atoms? p = some (atoms p) from readOpen?_of_open _ h.1, ih h.2]
      rfl
  rw [checked _ (List.forall_mem_cons.mpr ⟨Syntax.body_open c, Syntax.extraGuards_open c⟩)]
  rfl

theorem matrix_atoms_in_support (clause : Clause) {atom : ArithmeticSemiterm Empty 4}
    (member : atom ∈ atoms (Syntax.body clause)) : atom ∈ support clause :=
  List.mem_append_left _ member

variable {A : Type u} [ORingStructure A]

@[simp] theorem zeroTerm_value {ξ : Type v} {n : Nat} (bound : Fin n → A) (free : ξ → A) :
    zeroTerm.val bound free = (0 : A) := rfl

@[simp] theorem oneTerm_value {ξ : Type v} {n : Nat} (bound : Fin n → A) (free : ξ → A) :
    oneTerm.val bound free = (1 : A) := rfl

@[simp] theorem addTerm_value {ξ : Type v} {n : Nat} (x y : ArithmeticSemiterm ξ n)
    (bound : Fin n → A) (free : ξ → A) :
    (addTerm x y).val bound free = x.val bound free + y.val bound free := rfl

@[simp] theorem mulTerm_value {ξ : Type v} {n : Nat} (x y : ArithmeticSemiterm ξ n)
    (bound : Fin n → A) (free : ξ → A) :
    (mulTerm x y).val bound free = x.val bound free * y.val bound free := rfl

def pairValue (x y : A) : A := (x+y)*(x+y)+x

def binaryValue (tag : Fin 32) (x y : A) : A :=
  pairValue (ORingStructure.numeral tag.val) (pairValue x y) + 1

def atomValue {k : Nat} (symbol : RelationSymbol k) (values : Fin k → A) : A :=
  match symbol with
  | .equal => (1+1) * pairValue (values 0) (values 1) + 1
  | .member => (1+1) * pairValue (values 0) (values 1)

def signature (truth : A → Prop) : Signature A where
  zero := 0
  function := binaryValue
  equal x y := truth ((1+1)*pairValue x y+1)
  member x y := truth ((1+1)*pairValue x y)

theorem pairTerm_value {ξ : Type v} {n : Nat} (x y : ArithmeticSemiterm ξ n)
    (bound : Fin n → A) (free : ξ → A) :
    (pairTerm x y).val bound free = pairValue (x.val bound free) (y.val bound free) := by
  simp [pairTerm,pairValue]

theorem binaryTerm_value {ξ : Type v} {n : Nat} (tag : Fin 32)
    (x y : ArithmeticSemiterm ξ n) (bound : Fin n → A) (free : ξ → A) :
    (binaryTerm tag x y).val bound free = binaryValue tag (x.val bound free) (y.val bound free) := by
  simp [binaryTerm,binaryValue,pairTerm_value]

theorem terms_compatible (truth : A → Prop) :
    terms.Compatible (structureOf (signature truth)) (Arithmetic.standardModel A) := by
  intro k symbol values
  cases symbol with
  | zero =>
    change zeroTerm.val values Empty.elim = (0 : A)
    exact zeroTerm_value _ _
  | binary tag =>
    change (binaryTerm tag #0 #1).val values Empty.elim = binaryValue tag (values 0) (values 1)
    exact binaryTerm_value tag #0 #1 values Empty.elim

theorem term_value (truth : A → Prop) {ξ : Type v} {n : Nat}
    (term : Semiterm language ξ n) (bound : Fin n → A) (free : ξ → A) :
    (terms.translate term).val bound free =
      term.val (s := structureOf (signature truth)) bound free :=
  terms.eval_translate _ _ (terms_compatible truth) bound free term

theorem atomTerm_value (truth : A → Prop) {ξ : Type v} {n k : Nat}
    (symbol : RelationSymbol k) (arguments : Fin k → Semiterm language ξ n)
    (bound : Fin n → A) (free : ξ → A) :
    (atomTerm symbol arguments).val bound free =
      atomValue symbol (fun i => (arguments i).val (s := structureOf (signature truth)) bound free) := by
  cases symbol <;> simp [atomTerm,atomValue,pairTerm_value,term_value truth]

end OpenTuring.Theory.NF.FiniteAxioms.Numerical
