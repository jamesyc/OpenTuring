module
public import OpenTuring.Theory.ZF.Axioms
public import OpenTuring.SetTheory.Axioms.Semantics
public import OpenTuring.SetTheory.Arithmetic.Internal
public import OpenTuring.SetTheory.Membership.Formulas

open OpenTuring.SetTheory.Axioms

open OpenTuring.Logic.Membership
open OpenTuring.Theory.ZF
@[expose] public section

open OpenTuring

namespace OpenTuring.Logic.FirstOrder

/-- The ordinary membership theory, including only its pure schemas. -/
abbrev ZFModel {V : Type u} (E : V → V → Prop) := OpenTuring.Theory.ZF.Model E

variable {V : Type u} {E : V → V → Prop}

namespace ZFModel

variable (h : ZFModel E)
include h

theorem extensional (env : Nat → V) : Internal.Extensional E := by
  have ax := h fixedExt (Or.inl (by simp [FixedAxiom])) env
  exact fun x y eq => ax x y (fun p => (eq p).mp) (fun p => (eq p).mpr)

theorem empty (env : Nat → V) : ∃ a, OpenTuring.SetTheory.Arithmetic.Empty E a :=
  h fixedEmpty (Or.inl (by simp [FixedAxiom])) env

theorem pairing (env : Nat → V) (a b : V) : ∃ p, OpenTuring.SetTheory.Arithmetic.Pair E a b p := by
  obtain ⟨p, hp⟩ := h fixedPair (Or.inl (by simp [FixedAxiom])) env a b
  exact ⟨p, fun x => ⟨(hp x).1,(hp x).2⟩⟩

theorem union (env : Nat → V) (a : V) :
    ∃ u, ∀ x, E x u ↔ ∃ y, E y a ∧ E x y := by
  obtain ⟨p, hp⟩ := h fixedUnion (Or.inl (by simp [FixedAxiom])) env a
  exact ⟨p,fun x => ⟨(hp x).1,(hp x).2⟩⟩

theorem power (env : Nat → V) (a : V) :
    ∃ u, ∀ x, E x u ↔ ∀ y, E y x → E y a := by
  obtain ⟨p, hp⟩ := h fixedPower (Or.inl (by simp [FixedAxiom])) env a
  exact ⟨p,fun x => ⟨(hp x).1,(hp x).2⟩⟩

theorem omega (env : Nat → V) : ∃ w, OpenTuring.SetTheory.Arithmetic.Omega E w := by
  obtain ⟨w, data⟩ := h fixedOmega (Or.inl (by simp [FixedAxiom])) env
  refine ⟨w, ?_⟩
  simpa only [OpenTuring.SetTheory.Arithmetic.Omega, OpenTuring.SetTheory.Arithmetic.Inductive, OpenTuring.SetTheory.Arithmetic.Empty, OpenTuring.SetTheory.Arithmetic.Succ, iff_def, eval, pushValue] using data

theorem foundation (env : Nat → V) (a : V) (hasMember : ∃ x, E x a) :
    ∃ x, E x a ∧ ∀ y, E y x → ¬E y a :=
  h fixedFoundation (Or.inl (by simp [FixedAxiom])) env a hasMember

theorem separation_open {p : Formula} {n : Nat} (bound : Bound p (n + 1))
    (env : Nat → V) (source : V) :
    ∃ output, ∀ x, E x output ↔ E x source ∧ eval E p (pushValue env x) := by
  have ax := h (separationSchema n p) (Or.inr (Or.inl ⟨n,p,bound,rfl⟩))
  exact (OpenTuring.SetTheory.Axioms.eval_separation p env).mp (allPrefix_elim n ax env) source

theorem replacement_open {p : Formula} {n : Nat} (bound : Bound p (n + 2))
    (env : Nat → V)
    (functional : ∀ x y z, eval E p (pushValue (pushValue env y) x) →
      eval E p (pushValue (pushValue env z) x) → y = z) (source : V) :
    ∃ output, ∀ y, E y output ↔ ∃ x, E x source ∧ eval E p (pushValue (pushValue env y) x) := by
  have ax := h (replacementSchema n p) (Or.inr (Or.inr ⟨n,p,bound,rfl⟩))
  exact (OpenTuring.SetTheory.Axioms.eval_replacement p env).mp (allPrefix_elim n ax env) functional source

theorem operations (env : Nat → V) : OpenTuring.SetTheory.Membership.Operations E :=
  ⟨h.extensional env, h.empty env, h.pairing env, h.power env, h.union env⟩

open OpenTuring.SetTheory.Membership in
theorem pureSchemas :
    Schemas E (PureBinary E) := by
  constructor
  · intro r defined source anchor
    obtain ⟨n, p, env, meaning⟩ := defined.to_scoped source
    obtain ⟨t, ht⟩ := h.separation_open (n := n + 1) p.bound
      (pushValue env anchor) source
    exact ⟨t, fun x => (ht x).trans (and_congr_right fun _ => meaning x anchor)⟩
  · intro r defined functional source
    obtain ⟨n, p, env, meaning⟩ := defined.to_scoped source
    obtain ⟨t, ht⟩ := h.replacement_open p.bound env
      (fun x y z hy hz => functional x y z ((meaning x y).mp hy) ((meaning x z).mp hz)) source
    exact ⟨t, fun y => (ht y).trans (exists_congr fun x => and_congr_right fun _ => meaning x y)⟩

end ZFModel

end OpenTuring.Logic.FirstOrder
