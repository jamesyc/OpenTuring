module
public import OpenTuring.Logic.Stratification
public import OpenTuring.SetTheory.Axioms.Scope
public import OpenTuring.Logic.Membership.EqualityDerivations

/-! Pure New Foundations in the existing membership language.
Equality is supplied by the library's four logical equality axioms because
its underlying natural deduction has no primitive equality rules. The set
axioms themselves are extensionality and stratified comprehension. This
module adds no urelements, choice, counting, or Cantorian-sets axiom. -/
@[expose] public section

namespace OpenTuring.Theory.NF
open OpenTuring.Logic.Membership
open OpenTuring.SetTheory.Axioms

/-- Insert the new set in slot one, retaining the comprehension element in
slot zero and shifting every parameter by one. -/
def comprehensionFormula (body : Formula) : Formula :=
  .ex (.all (sourceIff (.mem 0 1) (rename (lift Nat.succ) body)))

/-- Universal closure over the `n` free parameters of a comprehension body. -/
def comprehensionSchema (n : Nat) (body : Formula) : Formula :=
  allPrefix n (comprehensionFormula body)

theorem comprehension_closed {n : Nat} {p : Formula} (bound : Bound p (n + 1)) :
    Closed (comprehensionSchema n p) := by
  apply allPrefix_bound
  have shifted := rename_bounded p bound (lift Nat.succ) (m := n + 2) (by
    intro i hi
    cases i <;> simp only [lift] <;> omega)
  simpa (disch := omega) [comprehensionFormula, sourceIff, Bound, Nat.add_assoc]
    using shifted

theorem comprehension_stratified {p : Formula} (h : Stratified p) :
    Stratified (comprehensionFormula p) := by
  obtain ⟨types, typed⟩ := h
  let parameters := fun i => types (i + 1)
  let setTypes := pushValue parameters (types 0 + 1)
  let bodyTypes := pushValue setTypes (types 0)
  refine ⟨parameters, types 0 + 1, types 0, ?_⟩
  apply StratifiedAt.sourceIff (types := bodyTypes) (by rfl)
  apply typed.rename (lift Nat.succ)
  intro i
  cases i <;> rfl

theorem comprehensionSchema_stratified {p : Formula} (h : Stratified p) (n : Nat) :
    Stratified (comprehensionSchema n p) :=
  (comprehension_stratified h).allPrefix n

/-- The logical equality axioms, kept separate from NF's set axioms. -/
def LogicalEqualityAxiom (p : Formula) : Prop :=
  p = fixedRefl ∨ p = fixedSym ∨ p = fixedTrans ∨ p = fixedEqElem

/-- Extensionality and all parameterized stratified comprehension instances. -/
def SetAxiom (p : Formula) : Prop :=
  p = fixedExt ∨ ∃ n body, Bound body (n + 1) ∧ Stratified body ∧
    p = comprehensionSchema n body

/-- Pure NF in classical first-order logic with equality. -/
def Axiom : Theory := fun p => LogicalEqualityAxiom p ∨ SetAxiom p

def Provable (p : Formula) : Prop := Theory.Derives Axiom p
def Consistent : Prop := Theory.Consistent Axiom

theorem logicalEquality_closed {p : Formula} (h : LogicalEqualityAxiom p) : Closed p := by
  rcases h with rfl | rfl | rfl | rfl <;>
    simp [fixedRefl, fixedSym, fixedTrans, fixedEqElem, Closed, Bound]

theorem setAxiom_closed {p : Formula} (h : SetAxiom p) : Closed p := by
  rcases h with rfl | ⟨n, body, bound, _, rfl⟩
  · simp [fixedExt, Closed, Bound]
  · exact comprehension_closed bound

theorem axiom_closed {p : Formula} (h : Axiom p) : Closed p :=
  h.elim logicalEquality_closed setAxiom_closed

theorem equalityDerivations : Theory.EqualityDerivations Axiom :=
  .of_axioms (.inl (.inl rfl)) (.inl (.inr (.inl rfl)))
    (.inl (.inr (.inr (.inl rfl)))) (.inl (.inr (.inr (.inr rfl))))

end OpenTuring.Theory.NF
