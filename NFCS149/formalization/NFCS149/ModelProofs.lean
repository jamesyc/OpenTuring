module

public import NFCS149.ModelSyntax
public import OpenTuring.Calculus.BinaryImplication.ModelTags
public import OpenTuring.Calculus.Detachment.Model
public import OpenTuring.Calculus.Detachment.ModelHeaders
public import OpenTuring.FirstOrder.Definability.FiniteLists

/-! An actual internally coded derivation predicate for the seven-row calculus.
It uses the generic detachment proof books and a separate internal header
closure. Neither predicate is defined by machine or source-loop reachability.
-/

@[expose] public section
namespace NFCS149.ModelProofs

open _root_.FirstOrder _root_.FirstOrder.Language
open OpenTuring.FirstOrder OpenTuring.Arithmetic.Model
open OpenTuring.Calculus.BinaryImplication.Model
open NFCS149.ModelSyntax

variable {A : Type} [L_arith.Structure A]

def Admissible (row : Calculus.Row) (rank cache : A) : Prop :=
  ltA A (zeroA A) cache ∧ (row = .cantorian → ltA A (zeroA A) rank)

noncomputable def Basis (formula : A) : Prop :=
  formula = zeroA A ∨ ∃ row ∈ Calculus.rowOrder, ∃ rank parameter cache,
    Admissible row rank cache ∧ formula = value row rank parameter cache

noncomputable abbrev Generated : A → Prop :=
  OpenTuring.Calculus.Detachment.Model.Proves imp Basis

noncomputable abbrev Safe : A → Prop :=
  OpenTuring.Calculus.Detachment.ModelHeaders.Safe imp (zeroA A) Generated

noncomputable def Atomic (formula : A) : Prop := modA A formula (ofNatA A 2) = zeroA A

noncomputable def OneImp (formula : A) : Prop :=
  ∃ a b, Atomic a ∧ Atomic b ∧ formula = imp a b

noncomputable def Shape (formula : A) : Prop :=
  Atomic formula ∨ OneImp formula ∨ ∃ a b, Atomic a ∧ OneImp b ∧ formula = imp a b

variable (hPA : A ⊨ PA)
include hPA

theorem basis_defined : Definable1 A Basis := by
  apply FiniteDefinable.or
  · exact (FiniteDefinableFunction.proj 0).eq (.const (zeroA A))
  · apply FiniteDefinable.exists_mem Calculus.rowOrder
    intro row _
    apply FiniteDefinable.ex
    apply FiniteDefinable.ex
    apply FiniteDefinable.ex
    exact ((definable_lt.app₂ (.const (zeroA A)) (.proj 3)).and
        ((FiniteDefinable.const (row = .cantorian)).imp
          (definable_lt.app₂ (.const (zeroA A)) (.proj 1)))).and
      ((FiniteDefinableFunction.proj 0).eq (value_defined hPA row (.proj 1) (.proj 2) (.proj 3)))

theorem generated_defined : Definable1 A Generated :=
  OpenTuring.Calculus.Detachment.Model.proves_defined hPA
    (imp_defined hPA (.proj 0) (.proj 1)) (basis_defined hPA)

theorem generated_zero : Generated (zeroA A) :=
  OpenTuring.Calculus.Detachment.Model.base hPA (Or.inl rfl)

theorem generated_row (row : Calculus.Row) (rank parameter cache : A)
    (guard : Admissible row rank cache) : Generated (value row rank parameter cache) :=
  OpenTuring.Calculus.Detachment.Model.base hPA (Or.inr ⟨row,
    by cases row <;> simp [Calculus.rowOrder], rank, parameter, cache, guard, rfl⟩)

theorem generated_mp {a b : A} (conditional : Generated (imp a b)) (antecedent : Generated a) :
    Generated b := OpenTuring.Calculus.Detachment.Model.mp hPA conditional antecedent

theorem atomic_defined : Definable1 A Atomic :=
  ((pa_definableFun2_mod hPA).app₂ (.proj 0) (.const (ofNatA A 2))).eq (.const (zeroA A))

theorem oneImp_defined : Definable1 A OneImp := by
  apply FiniteDefinable.ex
  apply FiniteDefinable.ex
  exact ((atomic_defined hPA).reindex ![1]).and
    (((atomic_defined hPA).reindex ![2]).and
      ((FiniteDefinableFunction.proj 0).eq (imp_defined hPA (.proj 1) (.proj 2))))

theorem shape_defined : Definable1 A Shape := by
  apply FiniteDefinable.or (atomic_defined hPA)
  apply FiniteDefinable.or (oneImp_defined hPA)
  apply FiniteDefinable.ex
  apply FiniteDefinable.ex
  exact ((atomic_defined hPA).reindex ![1]).and
    (((oneImp_defined hPA).reindex ![2]).and
      ((FiniteDefinableFunction.proj 0).eq (imp_defined hPA (.proj 1) (.proj 2))))

theorem atomic_atom (a b : A) : Atomic (atom a b) := atom_mod hPA a b

theorem not_atomic_imp (a b : A) : ¬Atomic (imp a b) := by
  intro atomic
  have zero := atomic
  rw [Atomic, imp_mod hPA] at zero
  exact (basicLaws_of_model hPA).succ_ne_zero _ zero

theorem shape_imp_inv {a b : A} (shape : Shape (imp a b)) : Atomic a ∧ Shape b := by
  rcases shape with atomic | ⟨x, y, hx, hy, eq⟩ | ⟨x, y, hx, hy, eq⟩
  · exact (not_atomic_imp hPA a b atomic).elim
  · obtain ⟨rfl, rfl⟩ := (imp_eq hPA).mp eq
    exact ⟨hx, Or.inl hy⟩
  · obtain ⟨rfl, rfl⟩ := (imp_eq hPA).mp eq
    exact ⟨hx, Or.inr (Or.inl hy)⟩

theorem row_shape (row : Calculus.Row) (rank parameter cache : A) :
    Shape (value row rank parameter cache) := by
  cases row <;>
    simp only [value, Calculus.expression, eval_atomExpr hPA, eval_impExpr hPA]
  · exact Or.inl (atomic_atom hPA ..)
  · exact Or.inr (Or.inl ⟨_, _, atomic_atom hPA .., atomic_atom hPA .., rfl⟩)
  · exact Or.inl (atomic_atom hPA ..)
  · exact Or.inr (Or.inl ⟨_, _, atomic_atom hPA .., atomic_atom hPA .., rfl⟩)
  · exact Or.inl (atomic_atom hPA ..)
  · exact Or.inr (Or.inr ⟨_, _, atomic_atom hPA ..,
      ⟨_, _, atomic_atom hPA .., atomic_atom hPA .., rfl⟩, rfl⟩)
  · exact Or.inl (atomic_atom hPA ..)

theorem generated_shape {formula : A} (proof : Generated formula) : Shape formula := by
  apply OpenTuring.Calculus.Detachment.Model.eliminate hPA (shape_defined hPA) ?_
    (fun major _ => (shape_imp_inv hPA major).2) proof
  rintro formula (rfl | ⟨row, _, rank, parameter, cache, _, rfl⟩)
  · have zeroAtom : atom (zeroA A) (zeroA A) = zeroA A := by
      rw [atom, pa_pairC_zero hPA, (basicLaws_of_model hPA).add_zero]
    exact Or.inl (zeroAtom ▸ atomic_atom hPA (zeroA A) (zeroA A))
  · exact row_shape hPA row rank parameter cache

theorem safe_defined : Definable1 A Safe :=
  OpenTuring.Calculus.Detachment.ModelHeaders.defined hPA
    (imp_defined hPA (.proj 0) (.proj 1)) (generated_defined hPA)

theorem safe_proof {formula : A} (proof : Generated formula) : Safe formula :=
  OpenTuring.Calculus.Detachment.ModelHeaders.proof hPA proof

theorem safe_zero : Safe (zeroA A) := safe_proof hPA (generated_zero hPA)

theorem safe_header {formula : A} (safe : Safe formula) : Safe (imp (zeroA A) formula) :=
  OpenTuring.Calculus.Detachment.ModelHeaders.header hPA safe

theorem safe_mp {a b : A} (conditional : Safe (imp a b)) (antecedent : Safe a) : Safe b :=
  OpenTuring.Calculus.Detachment.ModelHeaders.mp hPA (atomic := Atomic)
    (fun eq => (imp_eq hPA).mp eq) (not_atomic_imp hPA (zeroA A))
    (fun proof => (shape_imp_inv hPA (generated_shape hPA proof)).1)
    (generated_mp hPA) conditional antecedent

theorem safe_two_iff : Safe (ofNatA A 2) ↔ Generated (ofNatA A 2) := by
  refine ⟨fun safe => ?_, safe_proof hPA⟩
  apply OpenTuring.Calculus.Detachment.ModelHeaders.proved_of_atomic hPA
    (atomic := Atomic) (not_atomic_imp hPA (zeroA A)) safe
  have twoAtom : atom (zeroA A) (ofNatA A 1) = ofNatA A 2 := by
    rw [atom, show pairC A (ofNatA A 1) (zeroA A) = ofNatA A 1 from ?_, pa_ofNat_add hPA]
    rw [show ofNatA A 1 = succA A (zeroA A) from rfl, pa_pairC_axis_succ hPA,
      pa_pairC_zero hPA, pa_zero_add hPA]
  exact twoAtom ▸ atomic_atom hPA (zeroA A) (ofNatA A 1)

end NFCS149.ModelProofs
