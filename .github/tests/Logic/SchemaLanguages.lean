module
import OpenTuring.Logic.Expanded
import OpenTuring.Theory.ZF.Adapters.Membership

open OpenTuring.Logic.Membership

set_option warningAsError true in
assert_not_imported OpenTuring.Calculus.RelationEquations.ClassAlgebra OpenTuring.SetTheory.Square.FromClassModel

open OpenTuring.Logic.FirstOrder OpenTuring.SetTheory.Membership

variable {V : Type} {E G : V → V → Prop}

/-- A class graph can be total and functional while all schemas stay pure. -/
example (zf : ZFModel E) (graph : ∀ x, ∃ y, G x y ∧ ∀ z, G x z → z = y) :
    ModelWithSchemas (ZFModel E ∧ ∀ x, ∃ y, G x y ∧ ∀ z, G x z → z = y) E (PureBinary E) :=
  ⟨⟨zf, graph⟩, zf.pureSchemas⟩

/-- If the expansion admits every formula, a client may use just a chosen fragment. -/
example (expanded : Schemas E (Expanded.Binary E G)) (allowed : (V → V → Prop) → Prop) :
    Schemas E (fun r => Expanded.Binary E G r ∧ allowed r) :=
  expanded.restrict (fun _ h => h.1) (fun _ h => h.1)

/-- The two schemas can admit different languages on the same underlying model. -/
example (zf : ZFModel E) (sep : Separation E (Expanded.Binary E G)) :
    ModelWithSchemas (ZFModel E) E (Expanded.Binary E G) (PureBinary E) :=
  ⟨zf, sep, zf.pureSchemas.replacement⟩

example (h : Pairing E) (a b : V) : OpenTuring.SetTheory.Arithmetic.Pair E a b (h.pair a b) := h.mem_pair a b
example (h : Unions E) (a x : V) : E x (h.union a) ↔ ∃ y, E y a ∧ E x y := h.mem_union a x

-- Restrict just Replacement without changing the Separation language or base.
example {base : Prop} {S R R' : (V → V → Prop) → Prop}
    (model : ModelWithSchemas base E S R) (included : ∀ r, R' r → R r) :
    ModelWithSchemas base E S R' := model.restrict (fun _ h => h) included

example {base target : Prop} {S R : (V → V → Prop) → Prop}
    (model : ModelWithSchemas base E S R) (weaken : base → target) :
    ModelWithSchemas target E S R := model.mapBase weaken
