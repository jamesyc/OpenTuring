module
public import OpenTuring.Logic.Membership.Soundness
@[expose] public section

namespace OpenTuring.Logic.Membership

variable {V : Type u} (mem : V → V → Prop)

/-- A membership structure with a nonempty carrier that satisfies the theory. -/
structure Theory.NonemptyModel (T : Theory) where
  Carrier : Type u
  mem : Carrier → Carrier → Prop
  nonempty : Nonempty Carrier
  satisfies : T.AssignmentValid mem

/-- Every deduction from a theory is valid in each structure satisfying its axioms. -/
theorem Theory.provable_valid {T : Theory} (model : T.AssignmentValid mem) {p : Formula}
    (proved : T.Derives p) (env : Nat → V) : eval mem p env := by
  obtain ⟨context, axioms, deduction⟩ := proved
  exact sound mem deduction env (fun q hq => model q (axioms q hq) env)

/-- Soundness gives consistency for any axiom predicate with an inhabited model. -/
theorem Theory.consistent_of_model (T : Theory) (inhabited : Nonempty V)
    (model : T.AssignmentValid mem) : T.Consistent := by
  rintro ⟨Γ, axioms, proof⟩
  obtain ⟨point⟩ := inhabited
  exact (sound mem proof) (fun _ => point) (fun p hp => model p (axioms p hp) _)

theorem Theory.NonemptyModel.consistent {T : Theory} (M : T.NonemptyModel) : T.Consistent :=
  T.consistent_of_model M.mem M.nonempty M.satisfies

end OpenTuring.Logic.Membership
