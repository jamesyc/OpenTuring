module
public import OpenTuring.Theory.Berkeley.Extension
public import OpenTuring.Logic.Membership.Extensions
public import OpenTuring.Logic.SatisfactionSemantics

open OpenTuring.Logic.Membership
@[expose] public section

namespace OpenTuring.Theory.Berkeley

open OpenTuring.Logic.FirstOrder
open OpenTuring.Logic.Membership.UncheckedSetFormula

variable {V : Type u} (E : V → V → Prop)

def IsBijection (graph domain range : V) : Prop :=
  Internal.FunctionInto E graph domain range ∧
    (∀ y, E y range → ∃ x, E x domain ∧ OpenTuring.SetTheory.Arithmetic.At E graph x y) ∧
    (∀ x, E x domain → ∀ y, E y domain → ∀ z,
      OpenTuring.SetTheory.Arithmetic.At E graph x z → OpenTuring.SetTheory.Arithmetic.At E graph y z → x = y)

def IsInitialOrdinal (delta : V) : Prop :=
  Internal.OrdinalLike E delta ∧ ∀ alpha, E alpha delta → ∀ graph,
    ¬ IsBijection E graph alpha delta

def IsCriticalPoint (embedding kappa : V) : Prop :=
  (∀ alpha, E alpha kappa → OpenTuring.SetTheory.Arithmetic.At E embedding alpha alpha) ∧
    ∃ image, OpenTuring.SetTheory.Arithmetic.At E embedding kappa image ∧ kappa ≠ image

def IsBerkeley (omega delta : V) : Prop :=
  OpenTuring.SetTheory.Arithmetic.Omega E omega ∧ IsInitialOrdinal E delta ∧
    (∀ x, E x omega → E x delta) ∧
    ∀ domain, Internal.Transitive E domain ∧ E delta domain →
      ∀ eta, E eta delta → ∃ embedding kappa, E kappa delta ∧ E eta kappa ∧
        Internal.FunctionInto E embedding domain domain ∧
        Internal.InternallyElementaryOn E omega domain embedding ∧ IsCriticalPoint E embedding kappa

/-- One set has a moved member in every transitive set containing it. -/
def HasMovingSet (omega : V) : Prop :=
  ∃ witness, ∀ domain, Internal.Transitive E domain → E witness domain →
    ∃ embedding, Internal.FunctionInto E embedding domain domain ∧
      Internal.InternallyElementaryOn E omega domain embedding ∧
      ∃ x, E x witness ∧ ¬ OpenTuring.SetTheory.Arithmetic.At E embedding x x

theorem IsBerkeley.hasMovingSet {omega delta : V} (h : IsBerkeley E omega delta) :
    HasMovingSet E omega := by
  obtain ⟨omegaModel, _, included, criticals⟩ := h
  obtain ⟨zero, _, zeroOmega⟩ := omegaModel.1.1
  have zeroDelta := included zero zeroOmega
  refine ⟨delta, fun domain transitive contains => ?_⟩
  obtain ⟨embedding, kappa, below, _, mapping, elementary, _, image, graph, moved⟩ :=
    criticals domain ⟨transitive, contains⟩ zero zeroDelta
  refine ⟨embedding, mapping, elementary, kappa, below, fun fixed => ?_⟩
  obtain ⟨value, _, unique⟩ := mapping.1.1 kappa (transitive delta contains kappa below)
  exact moved ((unique kappa fixed).trans (unique image graph).symm)

variable {E} {depth : Nat} {env : Nat → V} {default : V}

theorem holds_bijection {g a b : Nat} (hg : g < depth) (ha : a < depth) (hb : b < depth) :
    holds E (bijection g a b) depth env default ↔ IsBijection E (env g) (env a) (env b) := by
  simp (disch := omega) only [bijection, IsBijection, allOf, holds_both, holds_functionInto,
    holds_eachIn, holds_someIn, holds_every, holds_implies, holds_graphValue, holds_eq,
    holds_neg, holds_falsity, not_false_eq_true, and_true, and_imp, OpenTuring.Store.get_set, OpenTuring.Store.get_set_other]

theorem holds_initialOrdinal {d : Nat} (hd : d < depth) :
    holds E (initialOrdinal d) depth env default ↔ IsInitialOrdinal E (env d) := by
  simp (disch := omega) only [initialOrdinal, IsInitialOrdinal, holds_both, holds_ordinal,
    holds_eachIn, holds_every, holds_neg, holds_bijection, OpenTuring.Store.get_set, OpenTuring.Store.get_set_other]

theorem holds_criticalPoint {j k : Nat} (hj : j < depth) (hk : k < depth) :
    holds E (criticalPoint j k) depth env default ↔ IsCriticalPoint E (env j) (env k) := by
  simp (disch := omega) only [criticalPoint, IsCriticalPoint, holds_both, holds_eachIn,
    holds_someSet, holds_graphValue, holds_neg, holds_eq, OpenTuring.Store.get_set, OpenTuring.Store.get_set_other]

theorem holds_berkeleyAt {w d : Nat} (hw : w < depth) (hd : d < depth) :
    holds E (berkeleyAt w d) depth env default ↔ IsBerkeley E (env w) (env d) := by
  simp (disch := omega) only [berkeleyAt, IsBerkeley, allOf, holds_both, holds_omegaSet,
    holds_initialOrdinal, holds_subset, holds_every, holds_implies, holds_transitive,
    holds_mem, holds_eachIn, holds_someSet, holds_someIn, holds_functionInto,
    holds_internallyElementaryOn, holds_criticalPoint, holds_neg, holds_falsity,
    not_false_eq_true, and_true, OpenTuring.Store.get_set, OpenTuring.Store.get_set_other]

theorem eval_berkeleyAxiom :
    eval E berkeleyAxiom env ↔ ∃ omega delta, IsBerkeley E omega delta := by
  let body := someSet fun omega => someSet fun delta => berkeleyAt omega delta
  have semantics : holds E body 0 env (env 0) ↔ ∃ omega delta, IsBerkeley E omega delta := by
    simp (disch := omega) only [body, holds_someSet, holds_berkeleyAt, OpenTuring.Store.get_set, OpenTuring.Store.get_set_other]
  exact (eval_congr_bound berkeleyAxiom berkeleyAxiom_closed
    (t := assignment 0 env (env 0)) (fun i hi => by omega)).trans semantics

/-- The meaning of the added sentence is independent of the base theory. -/
theorem Membership.models_withBerkeley_iff (base : OpenTuring.Logic.Membership.Theory) (inhabited : Nonempty V) :
    (Membership.withBerkeley base).AssignmentValid E ↔ base.AssignmentValid E ∧ ∃ omega delta, IsBerkeley E omega delta :=
  OpenTuring.Logic.Membership.Theory.assignmentValid_adjoin_iff_of_eval_iff base berkeleyAxiom E inhabited
    (fun _ => eval_berkeleyAxiom)

end OpenTuring.Theory.Berkeley
