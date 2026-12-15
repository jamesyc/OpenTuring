module
public import OpenTuring.Theory.NF.Cantorian
public import OpenTuring.SetTheory.Membership.StratifiedFormulas.Cardinals
public import OpenTuring.Theory.NF.Operations
public import OpenTuring.Theory.NF.RelationGraph
public import OpenTuring.Theory.NF.RelationImage
public import OpenTuring.SetTheory.Membership.PowerSet

public import OpenTuring.SetTheory.Graphs.TypedCantor

/-! Singleton images, powersets, and represented cardinal operations in pure
NF. No Counting, Choice, CS, or Infinity principle is assumed. -/
@[expose] public section

namespace OpenTuring.Theory.NF
open OpenTuring.SetTheory.Arithmetic
open OpenTuring.SetTheory.Membership
open OpenTuring.SetTheory.Cantorian
open OpenTuring.Logic.FirstOrder.Internal

variable {V : Type u} {E : V → V → Prop}



namespace SetModel

noncomputable def singletons (model : SetModel E) (a : V) : V := (model.singletonImage_exists a).choose
theorem singletons_spec (model : SetModel E) (a : V) : SingletonImage E a (model.singletons a) :=
  (model.singletonImage_exists a).choose_spec

noncomputable def powerset (model : SetModel E) (a : V) : V := (model.power_exists a).choose
theorem powerset_spec (model : SetModel E) (a : V) : PowerSet E a (model.powerset a) :=
  (model.power_exists a).choose_spec

variable (model : SetModel E)
include model

theorem singletons_definable : Definable E (Fin.cases 0 (fun _ : Fin 1 => 1))
    (fun args => model.singletons (args 0) = args 1) := by
  letI := model.nonempty
  have h : Definable E (Fin.cases 0 (fun _ : Fin 1 => 1))
      (fun args => SingletonImage E (args 0) (args 1)) := Definable.singletonImage 0 1 rfl
  exact h.congr (fun args => ⟨fun spec => (model.singletons_spec _).unique model.extensional spec,
    fun same => same ▸ model.singletons_spec (args 0)⟩)

theorem powerset_definable : Definable E (Fin.cases 0 (fun _ : Fin 1 => 1))
    (fun args => model.powerset (args 0) = args 1) := by
  letI := model.nonempty
  have h : Definable E (Fin.cases 0 (fun _ : Fin 1 => 1))
      (fun args => PowerSet E (args 0) (args 1)) := Definable.powerSet 0 1 rfl
  exact h.congr (fun args => ⟨fun spec => (model.powerset_spec _).unique model.extensional spec,
    fun same => same ▸ model.powerset_spec (args 0)⟩)

theorem powerset_universal {a : V} (universal : ∀ x, E x a) : model.powerset a = a :=
  model.extensional _ _ (fun x => ⟨fun _ => universal x,
    fun _ => (model.powerset_spec a x).mpr (fun y _ => universal y)⟩)

theorem singletons_empty {empty : V} (emptySpec : Empty E empty) : model.singletons empty = empty := by
  apply model.extensional
  intro singleton
  constructor
  · intro member
    obtain ⟨x, hx, _⟩ := (model.singletons_spec empty singleton).mp member
    exact (emptySpec x hx).elim
  · intro member
    exact (emptySpec singleton member).elim

/-- The typed Cantor diagonal excludes an injection from a powerset into the
singleton image. It constructs the diagonal set directly from the alleged graph. -/
theorem powerset_not_injects_singletons (a : V) : ¬Injects E (model.powerset a) (model.singletons a) := by
  refine OpenTuring.SetTheory.Membership.powerset_not_injects_singletonImage (S := fun _ => True) ?_
    (fun first second => pair_unique model.extensional first second) ?_ (model.singletons_spec a)
  · intro P defined
    obtain ⟨d, spec⟩ := defined.set_exists model
    exact ⟨d, trivial, spec⟩
  · intro x
    exact (model.powerset_spec a x).trans ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩

theorem universal_not_injects_singletons {a : V} (universal : ∀ x, E x a) :
    ¬Injects E a (model.singletons a) := by
  simpa only [model.powerset_universal universal] using model.powerset_not_injects_singletons a

end SetModel
end OpenTuring.Theory.NF
