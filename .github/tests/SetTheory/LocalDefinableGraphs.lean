module
import OpenTuring.SetTheory.Membership.DefinableGraphs

set_option warningAsError true in
assert_not_imported Foundation OpenTuring.SetTheory.Square.Context OpenTuring.Theory.ZF.Axioms

open OpenTuring.Logic.Membership OpenTuring.Logic.FirstOrder
open OpenTuring.SetTheory.Membership OpenTuring.SetTheory.Arithmetic
universe u

-- This input relation permits every output outside d. Local functionality is
-- enough to collect its identity graph on d; no off-domain witness is required.
example {V : Type u} {E : V → V → Prop}
    (extensional : Internal.Extensional E) (pairs : Pairing E)
    (replacement : Replacement E (PureBinary E)) (d : V) :
    ∃ f, FunctionOn E f d ∧ ∀ x y, At E f x y ↔ E x d ∧ x = y := by
  let P := fun x y => (E x d ∧ x = y) ∨ ¬ E x d
  have defined : PureBinary E P := by
    let body : ScopedFormula 3 := .either (.both (.memAt 0 2) (.eqAt 0 1)) (.neg (.memAt 0 2))
    exact PureBinary.of_scoped body (fun _ => d) (fun _ _ => Iff.rfl)
  have localUnique : ∀ x, E x d → ∀ y z, P x y → P x z → y = z := by
    intro x hx y z hy hz
    exact ((hy.resolve_right (fun h => h hx)).2).symm.trans ((hz.resolve_right (fun h => h hx)).2)
  obtain ⟨f, hf, reads⟩ := graph_of_definable extensional pairs replacement defined d localUnique
    (fun x hx => ⟨x, Or.inl ⟨hx, rfl⟩⟩)
  refine ⟨f, hf, fun x y => (reads x y).trans ?_⟩
  constructor
  · rintro ⟨hx, hy | outside⟩
    · exact ⟨hx, hy.2⟩
    · exact (outside hx).elim
  · rintro ⟨hx, same⟩
    exact ⟨hx, Or.inl ⟨hx, same⟩⟩
