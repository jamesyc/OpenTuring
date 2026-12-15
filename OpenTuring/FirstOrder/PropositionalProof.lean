module
public import Foundation.FirstOrder.LK.Basic

/-! Bounded propositional proof construction in the existing LK calculus.
Each successful branch returns an actual derivation. Quantified formulas are
treated as indivisible literals, so this procedure makes no first-order
completeness claim. It is used to assemble fixed finite proof templates. -/
@[expose] public section
namespace OpenTuring.FirstOrder.PropositionalProof
open FFL FFL.FirstOrder

variable {L : Language} [L.DecidableEq]

omit [L.DecidableEq] in
theorem context_cons (done pending : List (Proposition L)) (p : Proposition L) :
    ((done ++ p :: pending : List (Proposition L)) : Multiset (Proposition L)) =
      ((done ++ pending : List (Proposition L)) : Multiset (Proposition L)) + ⦃p⦄ := by
  simp only [←Multiset.coe_add,←Multiset.cons_coe]
  rw [←Multiset.add_atom_eq_cons]
  abel

/-- Search a finite propositional decomposition, returning its checked LK tree.
Failure only means that the supplied fuel or this propositional method did not
close the sequent. -/
def search : (fuel : Nat) → (done pending : List (Proposition L)) →
    Option (LK.Derivation ((done ++ pending : List (Proposition L)) : Multiset (Proposition L)))
  | 0, _, _ => none
  | _ + 1, _, [] => none
  | fuel + 1, done, p :: pending =>
      if closed : ∼p ∈ done then
        some (OneSidedLK.close p (Multiset.Traversal.ofList (done ++ p :: pending))
          (by simp) (by simp [closed]))
      else match p with
      | .verum => some (OneSidedLK.top (Multiset.Traversal.ofList (done ++ ⊤ :: pending))
          (by
            simp only [Multiset.mem_coe,List.mem_append,List.mem_cons]
            exact Or.inr (Or.inl rfl)))
      | .falsum => (search fuel done pending).map fun proof =>
          (proof.weakening (φ := ⊥)).cast (context_cons done pending ⊥).symm
      | .and p q => (search fuel done (p :: pending)).bind fun first =>
          (search fuel done (q :: pending)).map fun second =>
          ((LK.Derivation.and (Γ := (done ++ pending : List (Proposition L)))
            (φ := p) (ψ := q) (first.cast (context_cons done pending p))
            (second.cast (context_cons done pending q))).cast (context_cons done pending (p ⋏ q)).symm)
      | .or p q => (search fuel done (p :: q :: pending)).map fun proof =>
          (LK.Derivation.or (Γ := (done ++ pending : List (Proposition L)))
            (φ := p) (ψ := q) (proof.cast (by
              rw [context_cons,context_cons]
              abel))).cast (context_cons done pending (p ⋎ q)).symm
      | p => (search fuel (p :: done) pending).map fun proof =>
          proof.cast (by
            simp only [List.cons_append,←Multiset.coe_add,←Multiset.cons_coe]
            rw [←Multiset.add_atom_eq_cons,←Multiset.add_atom_eq_cons]
            abel)

/-- The Boolean control flow of `search`, without its derivation payload. -/
def check : Nat → List (Proposition L) → List (Proposition L) → Bool
  | 0, _, _ => false
  | _ + 1, _, [] => false
  | fuel + 1, done, p :: pending =>
      if ∼p ∈ done then true
      else match p with
      | .verum => true
      | .falsum => check fuel done pending
      | .and p q => check fuel done (p :: pending) && check fuel done (q :: pending)
      | .or p q => check fuel done (p :: q :: pending)
      | p => check fuel (p :: done) pending

omit [L.DecidableEq] in
theorem isSome_bind_map {α β γ : Type u} (first : Option α) (second : Option β)
    (combine : α → β → γ) :
    (first.bind fun a => second.map (combine a)).isSome = (first.isSome && second.isSome) := by
  cases first <;> cases second <;> rfl

theorem search_isSome (fuel : Nat) (done pending : List (Proposition L)) :
    (search fuel done pending).isSome = check fuel done pending := by
  induction fuel generalizing done pending with
  | zero => rfl
  | succ fuel ih =>
    cases pending with
    | nil => rfl
    | cons p pending =>
      by_cases closed : ∼p ∈ done
      · simp [search,check,closed]
      · cases p <;> simp_all [search,check,isSome_bind_map]

/-- The externally supplied success certificate is checked by ordinary kernel
reduction. The returned value contains only actual LK inference constructors. -/
def build (fuel : Nat) (context : List (Proposition L))
    (success : (search fuel [] context).isSome = true) :
    LK.Derivation (context : Multiset (Proposition L)) :=
  ((search fuel [] context).get success).cast (by simp)

def checked (fuel : Nat) (context : List (Proposition L))
    (success : check fuel [] context = true) :
    LK.Derivation (context : Multiset (Proposition L)) :=
  build fuel context ((search_isSome fuel [] context).trans success)

end OpenTuring.FirstOrder.PropositionalProof
