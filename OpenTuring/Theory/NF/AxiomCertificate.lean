module

public import OpenTuring.Theory.NF.Axioms
public import OpenTuring.Logic.StratificationCertificate

/-! A finite executable certificate for each axiom of pure NF. The infinite
comprehension schema is enumerated by finite annotated formulas and finite
lists of integer types. This is a standard-syntax certificate theorem; an
arithmetization for arbitrary internal proof codes is a separate construction.
-/

@[expose] public section
namespace OpenTuring.Theory.NF
open OpenTuring.Logic.Membership
open OpenTuring.SetTheory.Axioms

inductive AxiomCertificate where
  | equalityReflexivity
  | equalitySymmetry
  | equalityTransitivity
  | equalityMembership
  | extensionality
  | comprehension (labels : List Int) (body : TypeAnnotatedFormula)
  deriving DecidableEq, Repr

namespace AxiomCertificate

def formula : AxiomCertificate → Formula
  | .equalityReflexivity => fixedRefl
  | .equalitySymmetry => fixedSym
  | .equalityTransitivity => fixedTrans
  | .equalityMembership => fixedEqElem
  | .extensionality => fixedExt
  | .comprehension labels body => comprehensionSchema (labels.length - 1) body.formula

def check : AxiomCertificate → Bool
  | .comprehension labels body => decide (0 < labels.length) && body.check labels
  | _ => true

theorem sound (certificate : AxiomCertificate) (checked : certificate.check = true) :
    Axiom certificate.formula := by
  cases certificate with
  | equalityReflexivity => exact Or.inl (Or.inl rfl)
  | equalitySymmetry => exact Or.inl (Or.inr (Or.inl rfl))
  | equalityTransitivity => exact Or.inl (Or.inr (Or.inr (Or.inl rfl)))
  | equalityMembership => exact Or.inl (Or.inr (Or.inr (Or.inr rfl)))
  | extensionality => exact Or.inr (Or.inl rfl)
  | comprehension labels body =>
    have checks : 0 < labels.length ∧ body.check labels = true := by
      simpa only [check, Bool.and_eq_true, decide_eq_true_eq] using checked
    obtain ⟨bound, typed⟩ := body.sound labels checks.2
    refine Or.inr (Or.inr ⟨labels.length - 1, body.formula, ?_,
      ⟨TypeAnnotatedFormula.types labels, typed⟩, rfl⟩)
    have length : labels.length - 1 + 1 = labels.length := by omega
    simpa only [length] using bound

private theorem finite_labels (types : Nat → Int) (n i : Nat) (bound : i < n) :
    TypeAnnotatedFormula.types (List.ofFn (fun j : Fin n => types j.val)) i = types i := by
  have h : i < (List.ofFn (fun j : Fin n => types j.val)).length := by
    simpa only [List.length_ofFn] using bound
  simp only [TypeAnnotatedFormula.types, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem h, Option.getD_some, List.getElem_ofFn]

theorem complete {p : Formula} (hAxiom : Axiom p) :
    ∃ certificate : AxiomCertificate, certificate.formula = p ∧ certificate.check = true := by
  rcases hAxiom with equality | set
  · rcases equality with rfl | rfl | rfl | rfl
    · exact ⟨.equalityReflexivity, rfl, rfl⟩
    · exact ⟨.equalitySymmetry, rfl, rfl⟩
    · exact ⟨.equalityTransitivity, rfl, rfl⟩
    · exact ⟨.equalityMembership, rfl, rfl⟩
  · rcases set with rfl | ⟨n, body, bounded, ⟨types, typed⟩, rfl⟩
    · exact ⟨.extensionality, rfl, rfl⟩
    · let labels := List.ofFn (fun i : Fin (n + 1) => types i.val)
      have length : labels.length = n + 1 := List.length_ofFn
      have agrees : ∀ i, i < n + 1 → types i = TypeAnnotatedFormula.types labels i := by
        intro i bound
        exact (finite_labels types (n + 1) i bound).symm
      have typed' := (stratifiedAt_agree bounded types (TypeAnnotatedFormula.types labels) agrees).mp typed
      obtain ⟨annotated, same, checked⟩ := TypeAnnotatedFormula.complete body labels
        (by simpa only [length] using bounded) typed'
      refine ⟨.comprehension labels annotated, ?_, ?_⟩
      · simp only [formula, length, Nat.add_sub_cancel, same]
      · simp only [check, length, Nat.zero_lt_succ, decide_true, checked, Bool.true_and]

theorem axiom_iff_certificate (p : Formula) :
    Axiom p ↔ ∃ certificate : AxiomCertificate,
      certificate.formula = p ∧ certificate.check = true :=
  ⟨complete, fun ⟨certificate, same, checked⟩ => same ▸ certificate.sound checked⟩

end AxiomCertificate
end OpenTuring.Theory.NF
