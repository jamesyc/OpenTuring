module
public import Berkeley_279.Proof.Consistency
public import OpenTuring.Theory.ZF.OmegaCalibration

open OpenTuring.Logic.Membership

@[expose] public section

namespace Berkeley_279

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open OpenTuring.Arithmetic.Machine OpenTuring.Theory.ZF.OmegaCalibration

abbrev AbsorbsOmegaConsequences (T : ArithmeticTheory) := Absorbs Theory.Axiom T

abbrev InternalRefutationForcesHalting (T : ArithmeticTheory) [T.Δ₁] :=
  RefutationForces T (haltsDef Machine.machine).val

theorem exactClaim_of_absorb_and_forces (T : ArithmeticTheory) [T.Δ₁]
    (absorb : AbsorbsOmegaConsequences T) (forces : InternalRefutationForcesHalting T) :
    IndependenceChallenge := by
  have negative (consistent : Theory.Consistent) :
      ¬Theory.Provable (OpenTuring.Logic.Membership.Neg haltingSentence) := by
    apply neg_unprovable (fun _ => Or.inl) haltingSentence_reads_clock absorb forces
    exact fun halt => nonhalting_of_consistent consistent ((eval_blankHalting_iff_halts Machine.machine).mp halt)
  exact ⟨fun consistent => ⟨nonhalting_iff_consistency.mpr consistent, negative consistent⟩,
    fun sound => ⟨halting_unprovable_of_arithmetic_soundness sound,
      negative (Theory.consistent_of_arithmetic_soundness sound)⟩⟩

end Berkeley_279
