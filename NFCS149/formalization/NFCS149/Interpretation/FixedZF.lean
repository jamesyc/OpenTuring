module

public import NFCS149.Calibration
public import NFCS149.Interpretation.NFUCSModel
public import OpenTuring.Theory.NFU.FixedZF
public import OpenTuring.Logic.Membership.TheorySemantics

/-! The fixed graph-type ZF model obtained from the actual numerical
quotient. This is an external interpretation consequence, not the missing
NF+CS refutation compiler needed for the independence theorem. -/
@[expose] public section
namespace NFCS149.Interpretation

theorem zf_model_of_not_generated (no_contradiction : ¬Calculus.Generated 2) :
    Nonempty (OpenTuring.Logic.Membership.Theory.NonemptyModel.{0} OpenTuring.Theory.ZF.Axiom) := by
  obtain ⟨A, S, E, inhabited, model, infinity, cs⟩ :=
    nfu_infinity_cs_model_of_not_generated no_contradiction
  let : Nonempty A := inhabited
  exact ⟨⟨model.FixedPoint, model.FixedMembership, inferInstance, model.fixed_zf cs infinity⟩⟩

theorem zf_consistent_of_not_generated (no_contradiction : ¬Calculus.Generated 2) :
    OpenTuring.Theory.ZF.Consistent := by
  obtain ⟨model⟩ := zf_model_of_not_generated no_contradiction
  exact model.consistent

theorem zf_model_of_nonhalting (nonhalting : ¬machine.Halts) :
    Nonempty (OpenTuring.Logic.Membership.Theory.NonemptyModel.{0} OpenTuring.Theory.ZF.Axiom) :=
  zf_model_of_not_generated (fun generated => nonhalting (halts_iff_generated_two.mpr generated))

theorem zf_consistent_of_nonhalting (nonhalting : ¬machine.Halts) :
    OpenTuring.Theory.ZF.Consistent := by
  obtain ⟨model⟩ := zf_model_of_nonhalting nonhalting
  exact model.consistent

end NFCS149.Interpretation
