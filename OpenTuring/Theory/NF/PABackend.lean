module
public import OpenTuring.Theory.NF.PAInduction
public import OpenTuring.ClassicalProof.Arithmetic.ModelTheory
public import OpenTuring.Arithmetic.Model.PA.Axioms

/-! Expose the constructed internal natural numbers to the library's bounded
arithmetic backend. The adapter reuses the named/bounded syntax equivalence
and the PA induction theorem; it does not add an arithmetic model assumption
to NF. -/
@[expose] public section
namespace OpenTuring.Theory.NF.NaturalSystem
open _root_.FirstOrder _root_.FirstOrder.Language
open OpenTuring.ClassicalProof.Arithmetic
open OpenTuring.ClassicalProof.Arithmetic.Translation
open OpenTuring.Arithmetic.Model
variable {V : Type u} {E : V → V → Prop}
variable (natural : NaturalSystem E) (model : SetModel E)

theorem bounded_paModel :
    letI := natural.paStructure model
    PAM natural.Carrier ⊨ PA := by
  let := natural.paStructure model
  let := natural.paModel model
  exact models_withInduction_pam (admitted := fun _ => True)
    (fun _ _ => True) (fun _ _ _ => trivial)

/-- Both syntax backends evaluate in the same internal natural domain. -/
theorem guarded_bounded (p : L_arith.Sentence) (env : Nat → natural.Carrier) :
    letI := natural.paStructure model
    natural.Guarded model (bfToPA p) (fun i => (env i).val) ↔
      PAM natural.Carrier ⊨ p := by
  let := natural.paStructure model
  let values : Nat → PAM natural.Carrier := fun i => ⟨env i⟩
  exact (natural.guarded_subtype model (bfToPA p) env).trans
    ((PAM.holdsIn_iff_raw values (bfToPA p)).symm.trans
      (holdsIn_bfToPA p values default (fun i => i.elim0)))

end OpenTuring.Theory.NF.NaturalSystem
