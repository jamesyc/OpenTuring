module
public import OpenTuring.SetTheory.Membership.Formulas
public import OpenTuring.Logic.SetGraphs
public import OpenTuring.Logic.SetScope

/-! Obtain the least inductive set from ordinary Infinity and one instance
of pure Separation. The construction is independent of any named set
theory and reuses the membership library's inductive-set formula. -/
@[expose] public section
namespace OpenTuring.SetTheory.Membership
open OpenTuring.Logic.Membership
open OpenTuring.SetTheory.Arithmetic
variable {V : Type u} {E : V → V → Prop}

theorem inductive_formula_eval (env : Nat → V) :
    eval E (UncheckedSetFormula.inductiveSet 0 1) env ↔ Inductive E (env 0) := by
  have bound := UncheckedSetFormula.scope_inductiveSet (d := 1) (a := 0) (by decide)
  apply (eval_congr_bound _ bound (s := env)
    (t := UncheckedSetFormula.assignment 1 (fun _ => env 0) (env 0)) ?_).trans
  · exact UncheckedSetFormula.holds_inductiveSet (d := 1) (a := 0) (by decide)
  · intro i hi
    have same : i = 0 := by omega
    subst i
    rfl

theorem leastInductive_pure : PureBinary E (fun x _ => ∀a, Inductive E a → E x a) := by
  let p : Formula := .all (.imp (UncheckedSetFormula.inductiveSet 0 1) (.mem 1 0))
  apply PureBinary.of_formula p
  · exact (checkBound_sound _ _).mp (by decide +kernel)
  · intro env
    change (∀a, eval E (UncheckedSetFormula.inductiveSet 0 1) (pushValue env a) → E (env 0) a) ↔ _
    exact forall_congr' fun a => imp_congr (inductive_formula_eval (pushValue env a)) Iff.rfl

theorem omega_of_inductive (extensional : OpenTuring.Logic.FirstOrder.Internal.Extensional E)
    (separation : Separation E (PureBinary E)) {start : V} (inductiveStart : Inductive E start) :
    ∃omega, Omega E omega := by
  obtain ⟨omega,spec⟩ := separation _ leastInductive_pure start start
  have empty_unique {x y : V} (hx : Empty E x) (hy : Empty E y) : x = y :=
    extensional x y (fun z => ⟨fun hz => False.elim (hx z hz),fun hz => False.elim (hy z hz)⟩)
  have successor_unique {x y z : V} (hy : Succ E x y) (hz : Succ E x z) : y = z :=
    extensional y z (fun t => (hy t).trans (hz t).symm)
  obtain ⟨zero,empty,inStart⟩ := inductiveStart.1
  have zeroEvery : ∀a, Inductive E a → E zero a := by
    intro a ha
    obtain ⟨z,hz,inA⟩ := ha.1
    exact (empty_unique hz empty) ▸ inA
  refine ⟨omega,⟨⟨zero,empty,(spec zero).mpr ⟨inStart,zeroEvery⟩⟩,?_⟩,?_⟩
  · intro x hx
    obtain ⟨inStart,every⟩ := (spec x).mp hx
    obtain ⟨successor,step,member⟩ := inductiveStart.2 x inStart
    refine ⟨successor,step,(spec successor).mpr ⟨member,?_⟩⟩
    intro a ha
    obtain ⟨other,otherStep,inside⟩ := ha.2 x (every a ha)
    exact (successor_unique otherStep step) ▸ inside
  · intro a ha x hx
    exact ((spec x).mp hx).2 a ha

end OpenTuring.SetTheory.Membership
