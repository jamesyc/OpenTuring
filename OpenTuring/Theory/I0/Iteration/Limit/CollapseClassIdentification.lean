module
public import OpenTuring.SetTheory.Classes.Coded.SatisfactionAbsoluteness
public import OpenTuring.SetTheory.Classes.TransitiveClassStages
public import OpenTuring.SetTheory.Classes.FiniteConstructibleSubsets
public import OpenTuring.Theory.I0.Iteration.Ultrapower.UltrapowerTransitive
public import OpenTuring.FirstOrder.MembershipFragment
public import OpenTuring.Store
public import OpenTuring.FirstOrder.MembershipElementarity
public import OpenTuring.SetTheory.Classes.RelativeConstructibleModel
public import OpenTuring.SetTheory.Coding.OrdinalFormula
public import OpenTuring.SetTheory.Classes.RelativeConstructibleFormulas
public import OpenTuring.Theory.I0.Iteration.Ultrapower.DerivedUltrafilter
public import OpenTuring.Theory.I0.Iteration.Witness
public import OpenTuring.Theory.I0.Iteration.Ultrapower.UltrapowerCollapse
public import OpenTuring.Theory.I0.Iteration.Ultrapower.UltrapowerLos
public import Mathlib.Logic.Equiv.Defs

public section

open OpenTuring.SetTheory.Classes (RelativeConstructible relativeConstructible_defines)

open OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Classes (TransitiveClass)
open OpenTuring.SetTheory.Classes (ConstructiblePoint basePoint)

namespace OpenTuring.Theory.I0.Iteration

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

open OpenTuring.SetTheory.Classes (relativeConstructibleDef)
open OpenTuring.FirstOrder.MembershipFragment (Elementary Formula)
open OpenTuring.SetTheory.RelativeHierarchy
open OpenTuring.FirstOrder.MembershipFragment (lower lower_eval)

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] {X U : V}

def internallyConstructible : SetTheorySemisentence 1 :=
  “base. ∀ x, !relativeConstructibleDef base x”

theorem internallyConstructible_eval {M : Type} [SetStructure M] [Nonempty M]
    [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙] (base : M) :
    (lower internallyConstructible id Empty.elim).eval (· ∈ ·) ![base] ↔ ∀ x, RelativeConstructible base x := by
  have read := lower_eval (V := M) internallyConstructible id Empty.elim ![base]
  have h : internallyConstructible.Evalb ![base] ↔ ∀ x, RelativeConstructible base x := by
    simp [internallyConstructible, relativeConstructible_defines.iff, Matrix.vec_single_eq_const]
  exact (by simpa only [Semiformula.Evalb.eq_1, Function.comp_id, Empty.eq_elim] using read :
    _ ↔ internallyConstructible.Evalb ![base]).trans h

/-- A transitive ZF class containing all ordinals and satisfying
relative constructibility is the ambient relative constructible class. -/
theorem identify_internally_constructible {P : V → Prop} [TransitiveClass P] [Nonempty (Subtype P)]
    [(Subtype P)↓[ℒₛₑₜ] ⊧* 𝗭𝗙] (base : Subtype P) (transitive : IsTransitive base.val)
    (ordinals : ∀ a : Ordinal V, P a.val)
    (internal : (lower internallyConstructible id Empty.elim).eval (· ∈ ·) ![base]) (x : V) :
    P x ↔ RelativeConstructible base.val x := by
  letI : TransitiveClass.ContainsOmega P := ⟨ordinals (Ordinal.ω (V := V))⟩
  exact ⟨fun h => (TransitiveClass.constructible_iff base transitive ordinals ⟨x, h⟩).mp
      ((internallyConstructible_eval base).mp internal ⟨x, h⟩),
    TransitiveClass.contains_constructible base transitive ordinals⟩

variable [(ConstructiblePoint X)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

attribute [local irreducible] Admissible ValueAt MapAt

set_option maxHeartbeats 800000 in
/-- The collapse fixing the rank carrier is the original constructible
class. Both classes compute definable subsets from the same formula codes. -/
theorem identify_collapse_class (transitive : IsTransitive X)
    (filter : UltrafilterOn X U) (witnesses : ExistentialWitnesses (X := X) U)
    (hasValue : ∀ a, Admissible X a → ∃ y, ValueAt X U a y)
    (fixed : MapAt X U X X)
    (x : V) :
    (∃ a, Admissible X a ∧ ValueAt X U a x) ↔ RelativeConstructible X x := by
  obtain ⟨j, graph, elementary⟩ := transitive_elementary filter witnesses hasValue
  have identifies : X = (j (basePoint X)).val := (graph (basePoint X) X).mp fixed
  have present : ∃ a, Admissible X a ∧ ValueAt X U a X := by
    exact (congrArg (fun t : V => ∃ a, Admissible X a ∧ ValueAt X U a t) identifies).symm ▸
      (j (basePoint X)).property
  let carrier : CollapsePoint X U := ⟨X, present⟩
  letI : Nonempty (CollapsePoint X U) :=
    ⟨⟨((⊥ : Ordinal V) : V), collapse_contains_ordinals filter witnesses hasValue ⊥⟩⟩
  letI := collapse_models_zf filter witnesses hasValue
  have fixedPoint : j (basePoint X) = carrier := Subtype.ext identifies.symm
  have sourceOrd := OpenTuring.SetTheory.Classes.ordinal_in_class X
  have targetOrd := collapse_contains_ordinals filter witnesses hasValue
  have allSource : ∀ y : ConstructiblePoint X, RelativeConstructible (basePoint X) y := fun y =>
    (TransitiveClass.constructible_iff (basePoint X) transitive sourceOrd y).mpr y.property
  have allTarget := (elementary (lower internallyConstructible id Empty.elim) ![basePoint X]).mp
    ((internallyConstructible_eval (basePoint X)).mpr allSource)
  have sourceArgs : j ∘ (![basePoint X] : Fin 1 → ConstructiblePoint X) = ![carrier] := by
    funext i
    have key : i = 0 := Subsingleton.elim _ _
    subst i
    exact fixedPoint
  rw [sourceArgs] at allTarget
  exact identify_internally_constructible carrier transitive targetOrd allTarget x

theorem collapse_elementary_self (filter : UltrafilterOn X U) (witnesses : ExistentialWitnesses (X := X) U)
    (hasValue : ∀ a, Admissible X a → ∃ y, ValueAt X U a y)
    (identifies : ∀ x : V, (∃ a, Admissible X a ∧ ValueAt X U a x) ↔ RelativeConstructible X x) :
    ∃ j : ConstructiblePoint X → ConstructiblePoint X,
      (∀ x y, MapAt X U x.val y ↔ y = (j x).val) ∧ Elementary (· ∈ ·) j := by
  obtain ⟨j, graph, elementary⟩ := transitive_elementary filter witnesses hasValue
  let e : CollapsePoint X U ≃ ConstructiblePoint X :=
    { toFun := fun x => ⟨x.val, (identifies x.val).mp x.property⟩
      invFun := fun x => ⟨x.val, (identifies x.val).mpr x.property⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Subtype.ext rfl }
  refine ⟨e ∘ j, graph, fun φ vals => ?_⟩
  exact (elementary φ vals).trans (Formula.eval_equiv e (· ∈ ·) (· ∈ ·) (fun _ _ => Iff.rfl) φ (j ∘ vals))

end OpenTuring.Theory.I0.Iteration
