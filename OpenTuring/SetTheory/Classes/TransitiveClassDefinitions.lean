module
public import OpenTuring.SetTheory.Classes.TransitiveClass

/-! Interpret a finite definition in a transitive class as an ambient
definition. The resulting relation explicitly includes both class guards;
its finitely many set parameters are carried through the syntax translation.
-/
@[expose] public section
namespace OpenTuring.SetTheory.Classes.TransitiveClass
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.FirstOrder.MembershipFragment
variable {V : Type} [SetStructure V] [Nonempty V]
variable {P : V → Prop} [TransitiveClass P] [Nonempty (Subtype P)]

private theorem attach_two {W : Type*} {k : Nat} (x y : W) (params : Fin k → W) :
    attach ![x,y] params = x :> y :> params := by
  rw [show (![x,y] : Fin 2 → W) = Fin.cases x (Fin.cases y ![]) from rfl,
    attach_cons,attach_cons,attach_empty]
  rfl

omit [Nonempty V] in
theorem ambient_relation {r : Subtype P → Subtype P → Prop} (defined : ℒₛₑₜ-relation[Subtype P] r) :
    ∃ambient : V → V → Prop, (ℒₛₑₜ-relation[V] ambient) ∧
      (∀x y, ambient x y → P x ∧ P y) ∧
        ∀x y : Subtype P, ambient x.val y.val ↔ r x y := by
  obtain ⟨p,specification⟩ := defined.definable
  obtain ⟨k,body,params,reading⟩ := with_parameters p
  let read (x y : V) := (relativize P body).Eval (x :> y :> fun i => (params i).val) id
  have readDefined : ℒₛₑₜ-relation[V] read := by
    let terms : Fin (k+2) → SetTheorySemiterm V 2 := #0 :> #1 :> fun i => &((params i).val)
    refine ⟨(Rew.subst terms) ▹ relativize P body,fun env => ?_⟩
    have inputs : Semiterm.val env id ∘ terms = env 0 :> env 1 :> fun i => (params i).val := by
      funext i
      cases i using Fin.cases with
      | zero => rfl
      | succ j => cases j using Fin.cases <;> rfl
    rw [Semiformula.eval_substs,inputs]
  have correct (x y : Subtype P) : read x.val y.val ↔ r x y := by
    have step := relativize_eval body (attach ![x,y] params)
    have values : (fun i => (attach ![x,y] params i).val) =
        x.val :> y.val :> fun i => (params i).val := by
      rw [attach_two]
      funext i
      cases i using Fin.cases with
      | zero => rfl
      | succ j => cases j using Fin.cases <;> rfl
    rw [values] at step
    exact step.trans ((reading ![x,y]).trans (specification.iff ![x,y]))
  let ambient (x y : V) := P x ∧ P y ∧ read x y
  have ambientDefined : ℒₛₑₜ-relation[V] ambient :=
    ((TransitiveClass.defined (P := P)).retraction ![0]).and
      (((TransitiveClass.defined (P := P)).retraction ![1]).and readDefined)
  exact ⟨ambient,ambientDefined,fun _ _ holds => ⟨holds.1,holds.2.1⟩,
    fun x y => ⟨fun holds => (correct x y).mp holds.2.2,
      fun holds => ⟨x.property,y.property,(correct x y).mpr holds⟩⟩⟩

end OpenTuring.SetTheory.Classes.TransitiveClass
