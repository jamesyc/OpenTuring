module

public import OpenTuring.Logic.ProofTransfer.SequentMap
public import Foundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.Proof.Typed

@[expose] public section

/-! Typed public views of the coded sequent transport. -/

namespace OpenTuring.Logic.ProofTransfer.SequentMap

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic

variable {Source Target : Language} [Source.Encodable] [Source.LORDefinable]
variable [Target.Encodable] [Target.LORDefinable]
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable (F : SequentMap Source Target V)

/-- Translate a well-formed source sequent into a well-formed target sequent. -/
def mapSequent (fresh : V) (s : Sequent V Source) : Sequent V Target :=
  ⟨F.image fresh s.val, F.formulaSet fresh s.val_formulaSet⟩

@[simp] theorem mapSequent_val (fresh : V) (s : Sequent V Source) :
    (F.mapSequent fresh s).val = F.image fresh s.val := rfl

/-- Read an individual formula using the singleton sequent to certify target syntax. -/
noncomputable def mapFormula (fresh : V) (p : Bootstrapping.Formula V Source) :
    Bootstrapping.Formula V Target := by
  let singleton : Sequent V Source := {p}
  have hMember : p.val ∈ singleton.val := by simp [singleton]
  exact ⟨F.formula fresh p.val, F.formulaSet fresh singleton.val_formulaSet _ (F.member fresh hMember)⟩

@[simp] theorem mapFormula_val (fresh : V) (p : Bootstrapping.Formula V Source) :
    (F.mapFormula fresh p).val = F.formula fresh p.val := rfl

/-- Transport a typed derivation at an index large enough to be fresh.
The resulting derivation code witnesses derivability of the mapped sequent. -/
noncomputable def transport {T : Theory Source} [T.Δ₁] {U : Theory Target} [U.Δ₁]
    (rules : IntroRules F T U) {s : Sequent V Source}
    (proof : TDerivation (T.internalize V) s) (fresh : V) (bound : proof.val ≤ fresh) :
    TDerivation (U.internalize V) (F.mapSequent fresh s) := by
  have wellformed : DerivationOf T proof.val s.val := proof.derivationOf
  have translated : Derivable U (F.image fresh (fstIdx proof.val)) :=
    F.derivation (T := T) (U := U) rules wellformed.2 fresh bound
  rw [wellformed.1] at translated
  exact Derivable.toTDerivation (T := U.internalize V) (F.mapSequent fresh s) translated

end OpenTuring.Logic.ProofTransfer.SequentMap
