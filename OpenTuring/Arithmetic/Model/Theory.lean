module
public import OpenTuring.Arithmetic.Model.BasicLaws
public import OpenTuring.Arithmetic.Model.Induction

/-! Arithmetic theories assembled from independent laws and induction families. -/
@[expose] public section
namespace OpenTuring.Arithmetic.Model
open _root_.FirstOrder _root_.FirstOrder.Language

/-- Adjoin exactly the selected induction instances to the elementary arithmetic theory. -/
def withInduction (family : InductionFamily) : L_arith.Theory :=
  basicTheory ∪ family.theory

theorem basicLaws_of_model {A : Type*} [L_arith.Structure A] {family : InductionFamily}
    (model : A ⊨ withInduction family) : BasicLaws A :=
  BasicLaws.of_model (model.mono Set.subset_union_left)

theorem induction_of_model {A : Type*} [L_arith.Structure A] {family : InductionFamily}
    (model : A ⊨ withInduction family) : family.Holds A :=
  family.holds_of_model (model.mono Set.subset_union_right)

theorem models_withInduction_iff {A : Type*} [L_arith.Structure A]
    (family : InductionFamily) :
    A ⊨ withInduction family ↔ BasicLaws A ∧ family.Holds A :=
  Theory.model_union_iff.trans (and_congr BasicLaws.models_iff (family.models_iff))

/-- Build a theory model from independently supplied laws and selected induction. -/
theorem model_of_capabilities {A : Type*} [L_arith.Structure A] {family : InductionFamily}
    (laws : BasicLaws A) (induction : family.Holds A) : A ⊨ withInduction family :=
  (models_withInduction_iff family).mpr ⟨laws, induction⟩

end OpenTuring.Arithmetic.Model
