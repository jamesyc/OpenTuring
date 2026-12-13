module
public import OpenTuring.Theory.I3.Extension
public import OpenTuring.Logic.SatisfactionSemantics
public import OpenTuring.Logic.Membership.Extensions

open OpenTuring.Logic.Membership

/-! Semantics of the I₃ sentence over a chosen base theory. -/

@[expose] public section

open OpenTuring.Theory.I3

namespace OpenTuring.Logic.FirstOrder.Internal
open OpenTuring.SetTheory.Arithmetic (Omega Inductive At)
variable {V : Type u} (E : V → V → Prop)

def HasI3 : Prop :=
  ∃ w height stage embedding, Omega E w ∧ RankLike E height stage ∧ Inductive E height ∧
    FunctionInto E embedding stage stage ∧
    (∃ x y, E x stage ∧ E y stage ∧ At E embedding x y ∧ x ≠ y) ∧
    InternallyElementaryOn E w stage embedding

end OpenTuring.Logic.FirstOrder.Internal

namespace OpenTuring.Logic.Membership.UncheckedSetFormula
variable {V : Type u} {E : V → V → Prop} {env : Nat → V}

set_option maxHeartbeats 1500000 in
theorem holds_i3 :
    eval E i3Axiom env ↔ OpenTuring.Logic.FirstOrder.Internal.HasI3 E := by
  let body : UncheckedSetFormula := someSet fun w => someSet fun height => someSet fun stage => someSet fun embedding =>
    allOf [omegaSet w, rank height stage, inductiveSet height, functionInto embedding stage stage,
      someIn stage fun x => someIn stage fun y => both (graphValue embedding x y) (neg (eq x y)),
      internallyElementaryOn w stage embedding]
  have semantics : holds E body 0 env (env 0) ↔ OpenTuring.Logic.FirstOrder.Internal.HasI3 E := by
    simp (disch := omega) only [body, allOf, holds_someSet, holds_both, holds_omegaSet, holds_rank, holds_inductiveSet,
      holds_functionInto, holds_someIn, holds_graphValue, holds_neg, holds_eq, holds_internallyElementaryOn,
      holds_falsity, not_false_eq_true, and_true, OpenTuring.Store.get_set, OpenTuring.Store.get_set_other, OpenTuring.Logic.FirstOrder.Internal.HasI3]
    constructor
    · rintro ⟨w, a, s, f, omega, rank, limit, funIn, ⟨x, hx, y, hy, value, ne⟩, elementarity⟩
      exact ⟨w, a, s, f, omega, rank, limit, funIn, ⟨x, y, hx, hy, value, ne⟩, elementarity⟩
    · rintro ⟨w, a, s, f, omega, rank, limit, funIn, ⟨x, y, hx, hy, value, ne⟩, elementarity⟩
      exact ⟨w, a, s, f, omega, rank, limit, funIn, ⟨x, hx, y, hy, value, ne⟩, elementarity⟩
  exact (eval_congr_bound i3Axiom i3_closed (t := assignment 0 env (env 0)) (fun i hi => by omega)).trans semantics

end OpenTuring.Logic.Membership.UncheckedSetFormula

namespace OpenTuring.Theory.I3

open OpenTuring.Logic.FirstOrder

variable {V : Type u} {E : V → V → Prop}

/-- The semantic contribution of I₃ is independent of the chosen base theory. -/
theorem Membership.models_withI3_iff (base : OpenTuring.Logic.Membership.Theory) (inh : Nonempty V) :
    OpenTuring.Logic.Membership.Theory.AssignmentValid (Membership.withI3 base) E ↔
      base.AssignmentValid E ∧ OpenTuring.Logic.FirstOrder.Internal.HasI3 E :=
  OpenTuring.Logic.Membership.Theory.assignmentValid_adjoin_iff_of_eval_iff base i3Axiom E inh
    (fun _ => UncheckedSetFormula.holds_i3)

end OpenTuring.Theory.I3
