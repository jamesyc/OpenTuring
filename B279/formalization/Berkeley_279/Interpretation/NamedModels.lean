module
public import Berkeley_279.Interpretation.NamedTheory
public import Berkeley_279.Interpretation.ZFModel
public import OpenTuring.Calculus.CGB2.Named.Hulls
@[expose] public section

namespace Berkeley_279.NamedTheory
open OpenTuring.ClassicalProof.Named OpenTuring.ClassicalProof.CGB2Iso OpenTuring.Calculus.CGB2.Named
open OpenTuring.Calculus.CGB2.Primitive OpenTuring.Calculus.CGB2.Semantics

/-- An ordinary model of the explicitly stated named theory, with genuine
equality. This definition makes no model-existence assumption or claim. -/
def Model {V : Type u} (mem : V → V → Prop) : Prop :=
  ∀ p, Axiom p → ∀ s, OpenTuring.Calculus.CGB2.Named.Semantics.eval mem p s

private theorem eval_close {V : Type u} (mem nativeE : V → V → Prop)
    (p : Source.Formula) (s : Nat → V) (h : (close p).eval mem nativeE s) :
    p.eval mem nativeE s := by
  unfold close at h
  generalize List.range 9 = xs at h
  induction xs with
  | nil => exact h
  | cons x xs ih => exact ih (by simpa only [update_current] using h (s x))

theorem Model.matrix {V : Type u} {mem : V → V → Prop} (model : Model mem)
    (p : Source.Formula) (present : p ∈ matrices) (s : Nat → V) :
    p.eval mem (fun x y => x ≠ y) s := by
  have h := model _ (.inr (.inr ⟨p, present, rfl⟩)) (s ∘ sw)
  have decoded := (OpenTuring.Calculus.CGB2.Named.Semantics.eval_named mem (close p) (s ∘ sw)).mp h
  have env : (s ∘ sw) ∘ sw = s := by funext i; simp only [Function.comp_apply, sw_invol]
  rw [env] at decoded
  exact eval_close mem (fun x y => x ≠ y) p s decoded

private theorem pure_extensionality_meaning {V : Type u} (mem : V → V → Prop) (s : Nat → V) :
    Interpretation.pureExtensionality.eval mem (fun x y => x ≠ y) s ↔
      ((∀ z, mem z (s 1) ↔ mem z (s 0)) → ∀ z, mem (s 0) z → mem (s 1) z) := by
  classical
  simp [Interpretation.pureExtensionality, Interpretation.incomingAgreement,
    Formula.eval, OpenTuring.Store.set, not_imp, Decidable.not_imp_not, iff_iff_implies_and_implies]

/-- The native first matrix and the compiler's proved equality definition
recover full extensionality in the original membership structure. -/
theorem Model.first {V : Type u} {mem : V → V → Prop} (model : Model mem) (s : Nat → V) :
    Source.axiom1.eval mem (fun x y => x ≠ y) s := by
  classical
  apply (SetTheory.eval_axiom1 mem (fun x y => x ≠ y) s).mpr
  intro incoming unequal
  have ext (t : Nat → V) := (pure_extensionality_meaning mem t).mp
    (model.matrix _ (by simp [matrices]) t)
  have forward := ext s incoming
  let reverse := OpenTuring.Store.set (OpenTuring.Store.set s 0 (s 1)) 1 (s 0)
  have back : ∀ z, mem (s 1) z → mem (s 0) z := by
    have h := ext reverse (by simpa [reverse, OpenTuring.Store.set] using fun z => (incoming z).symm)
    simpa [reverse, OpenTuring.Store.set] using h
  have equality := (OpenTuring.Calculus.CGB2.Named.Semantics.eval_equalityDefinition mem 0 1 s).mp
    (model _ (.inr (.inl ⟨0, 1, rfl⟩)) s)
  exact unequal (equality.mpr (fun z => ⟨(incoming z).symm, ⟨forward z, back z⟩⟩)).symm

theorem Model.literals {V : Type u} {mem : V → V → Prop} (model : Model mem) :
    Interpretation.LiteralValid mem := by
  intro p hp s
  rcases hp with rfl | rfl | rfl | rfl
  · exact model.first s
  all_goals exact model.matrix _ (by simp [matrices]) s

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

theorem Model.gateHull {V : Type} [SetStructure V] [Nonempty V]
    (model : Model (fun x y : V => x ∈ y)) : OpenTuring.GateModel.GateHull V :=
  OpenTuring.Calculus.CGB2.Named.Semantics.gateHull_of_axioms (fun p proof => model p (.inl proof))

/-- Every model of the explicit ordinary named theory is a canonical model
of the exact native calculus on the same underlying membership relation. -/
theorem Model.native {V : Type} [SetStructure V] [Nonempty V]
    (model : Model (fun x y : V => x ∈ y)) : Interpretation.Model (fun x y : V => x ∈ y) := by
  let : OpenTuring.GateModel.GateHull V := model.gateHull
  exact ⟨gateValid_of_gateHull, model.literals⟩

end Berkeley_279.NamedTheory
