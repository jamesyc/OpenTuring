module

public import OpenTuring.Theory.NF.TaggedClosure
public import OpenTuring.Theory.NF.CardinalDescentOperations

/-! The actual internal tagged relation for the cardinal descent in pure NF.
Both its base predicate and exponential edge are given explicit homogeneous
stratification witnesses before the least-relation construction is applied.
-/

@[expose] public section
namespace OpenTuring.Theory.NF
open OpenTuring.SetTheory.Membership
open OpenTuring.SetTheory.Cardinal.TaggedDescent

variable {V : Type u} {E : V → V → Prop}

theorem SetModel.cardinalBase_definable (model : SetModel E) (bound : V) :
    Definable E (fun _ : Fin 1 => 0) (fun args => ¬Injects E (args 0) bound) := by
  letI := model.nonempty
  have body : Definable E (Fin.cases 0 (fun _ : Fin 1 => 0))
      (fun args => Injects E (args 1) (args 0)) := Definable.injects 1 0 rfl
  exact (body.instantiate 0 bound).not

theorem SetModel.cardinalExponential_definable (model : SetModel E) :
    Definable E (fun _ : Fin 2 => 0)
      (fun args => ∃ y, Equinumerous E (args 1) (model.singletons y) ∧ args 0 = model.powerset y) := by
  letI := model.nonempty
  let types : Fin 4 → Int := Fin.cases 0 (Fin.cases (-1) (fun _ => 0))
  have single : Definable E types (fun args => model.singletons (args 1) = args 0) := by
    have h := (model.singletons_definable.translate (-1)).rename types
      (Fin.cases (1 : Fin 4) (fun _ => 0)) (by intro i; cases i using Fin.cases <;> rfl)
    exact h.congr (fun _ => Iff.rfl)
  have equivalent : Definable E types (fun args => Equinumerous E (args 3) (args 0)) :=
    Definable.equinumerous 3 0 rfl
  have power : Definable E types (fun args => model.powerset (args 1) = args 2) := by
    have h := (model.powerset_definable.translate (-1)).rename types
      (Fin.cases (1 : Fin 4) (fun _ => 2)) (by intro i; cases i using Fin.cases <;> rfl)
    exact h.congr (fun _ => Iff.rfl)
  have predicate := (single.and (equivalent.and power)).ex_first.ex_first
  exact predicate.congr (by
    intro args
    change (∃ y image, model.singletons y = image ∧
      Equinumerous E (args 1) image ∧ model.powerset y = args 0) ↔ _
    constructor
    · rintro ⟨y, image, rfl, same, power⟩
      exact ⟨y, same, power.symm⟩
    · rintro ⟨y, same, power⟩
      exact ⟨y, model.singletons y, rfl, same, power.symm⟩)

noncomputable def SetModel.cardinalTaggedRelation (model : SetModel E)
    (universalSet : V) (universal : ∀ x, E x universalSet) :
    Relation (model.cardinalDescentOperations universalSet universal)
      (TaggedClosure.Admissible (E := E)) :=
  TaggedClosure.descentRelation model _
    (model.cardinalBase_definable (model.singletons universalSet)) model.cardinalExponential_definable

theorem SetModel.cardinalTaggedRelation_defined (model : SetModel E)
    (universalSet : V) (universal : ∀ x, E x universalSet) :
    TaggedClosure.Admissible (E := E) (model.cardinalTaggedRelation universalSet universal).holds :=
  TaggedClosure.descentRelation_defined model _
    (model.cardinalBase_definable (model.singletons universalSet)) model.cardinalExponential_definable

end OpenTuring.Theory.NF
