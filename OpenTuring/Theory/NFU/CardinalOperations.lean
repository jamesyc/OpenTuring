module
public import OpenTuring.Theory.NFU.RelationGraph
public import OpenTuring.SetTheory.Membership.StratifiedFormulas.Cardinals
public import OpenTuring.SetTheory.Membership.StratifiedFormulas.RelationImage

public import OpenTuring.SetTheory.Graphs.TypedCantor

/-! Boolean singleton images and powersets in a weak-extensional NFU model.
Every selected object carries sethood; all uniqueness arguments are guarded
by that evidence. Cardinal graphs use the shared membership contracts. -/
@[expose] public section
namespace OpenTuring.Theory.NFU
open OpenTuring.SetTheory.Arithmetic
open OpenTuring.SetTheory.Membership
open OpenTuring.SetTheory.Cantorian
open NF (Definable)

namespace SetModel
variable {V : Type u} {S : V → Prop} {E : V → V → Prop} [Nonempty V]
variable (model : SetModel S E)
include model

theorem universal_exists : ∃ a, S a ∧ ∀ x, E x a := by
  have defined : Definable E (fun _ : Fin 1 => 0) (fun _ => True) :=
    (Definable.eq 0 0 rfl).congr (fun _ => ⟨fun _ => trivial, fun _ => rfl⟩)
  obtain ⟨a, setA, spec⟩ := model.set_exists (P := fun _ => True) defined
  exact ⟨a, setA, fun x => (spec x).mpr trivial⟩

noncomputable def universalSet : V := model.universal_exists.choose

theorem universalSet_set : S model.universalSet := model.universal_exists.choose_spec.1

theorem universalSet_spec (x : V) : E x model.universalSet := model.universal_exists.choose_spec.2 x

theorem singletonImage_exists (a : V) : ∃ image, S image ∧ SingletonImage E a image := by
  let types : Fin 2 → Int := Fin.cases (-1) (fun _ => 0)
  have member : Definable E types (fun args => E (args 0) a) := Definable.mem_parameter 0 a
  have single : Definable E types (fun args => Pair E (args 0) (args 0) (args 1)) :=
    Definable.pair 0 0 1 rfl (by decide)
  exact model.set_exists (P := fun u => ∃ x, E x a ∧ Pair E x x u) (member.and single).ex_first

noncomputable def singletons (a : V) : V := (model.singletonImage_exists a).choose

theorem singletons_set (a : V) : S (model.singletons a) :=
  (model.singletonImage_exists a).choose_spec.1

theorem singletons_spec (a : V) : SingletonImage E a (model.singletons a) :=
  (model.singletonImage_exists a).choose_spec.2

theorem singletons_unique {a image : V} (setImage : S image) (spec : SingletonImage E a image) :
    model.singletons a = image :=
  model.extensional (model.singletons_set a) setImage
    (fun x => (model.singletons_spec a x).trans (spec x).symm)

theorem power_exists (a : V) : ∃ power, S power ∧ ∀ x, E x power ↔ S x ∧ Subset E x a :=
  model.set_exists (P := fun x => S x ∧ Subset E x a)
    ((model.set_defined (fun _ : Fin 1 => 0) 0).and (Definable.subset_to_parameter 0 a))

noncomputable def powerset (a : V) : V := (model.power_exists a).choose

theorem powerset_set (a : V) : S (model.powerset a) := (model.power_exists a).choose_spec.1

theorem powerset_spec (a x : V) : E x (model.powerset a) ↔ S x ∧ Subset E x a :=
  (model.power_exists a).choose_spec.2 x

theorem union_exists (a : V) : ∃ result, S result ∧ ∀ x, E x result ↔ ∃ y, E y a ∧ E x y := by
  let types : Fin 2 → Int := Fin.cases 1 (fun _ => 0)
  have within : Definable E types (fun args => E (args 0) a) := Definable.mem_parameter 0 a
  have member : Definable E types (fun args => E (args 1) (args 0)) := Definable.mem 1 0 rfl
  exact model.set_exists (P := fun x => ∃ y, E y a ∧ E x y) (within.and member).ex_first

theorem singletons_definable : Definable E (Fin.cases 0 (fun _ : Fin 1 => 1))
    (fun args => model.singletons (args 0) = args 1) := by
  have setImage := model.set_defined (Fin.cases 0 (fun _ : Fin 1 => 1)) 1
  have image : Definable E (Fin.cases 0 (fun _ : Fin 1 => 1))
      (fun args => SingletonImage E (args 0) (args 1)) := Definable.singletonImage 0 1 rfl
  exact (setImage.and image).congr (fun args =>
    ⟨fun h => model.singletons_unique h.1 h.2,
      fun same => same ▸ ⟨model.singletons_set (args 0), model.singletons_spec (args 0)⟩⟩)

theorem powerset_definable : Definable E (Fin.cases 0 (fun _ : Fin 1 => 1))
    (fun args => model.powerset (args 0) = args 1) := by
  let types : Fin 3 → Int := Fin.cases 0 (Fin.cases 0 (fun _ => 1))
  have setMember : Definable E types (fun args => S (args 0)) := model.set_defined types 0
  have subset : Definable E types (fun args => Subset E (args 0) (args 1)) :=
    Definable.subset 0 1 rfl
  have member : Definable E types (fun args => E (args 0) (args 2)) := Definable.mem 0 2 rfl
  have spec := (member.iff (setMember.and subset)).all_first
  have setPower := model.set_defined (Fin.cases 0 (fun _ : Fin 1 => 1)) 1
  apply (setPower.and spec).congr
  intro args
  constructor
  · intro h
    exact model.extensional (model.powerset_set (args 0)) h.1
      (fun x => (model.powerset_spec (args 0) x).trans (h.2 x).symm)
  · intro same
    refine ⟨same ▸ model.powerset_set (args 0), ?_⟩
    intro x
    change E x (args 1) ↔ S x ∧ Subset E x (args 0)
    rw [← same]
    exact model.powerset_spec (args 0) x

omit [Nonempty V] in
theorem relationImage_exists {R : V → V → Prop}
    (relation : Definable E (fun _ : Fin 2 => 0) (fun args => R (args 0) (args 1)))
    (a : V) : ∃ image, S image ∧ RelationImage E R a image := by
  have belongs : Definable E (fun _ : Fin 2 => 0) (fun args => E (args 0) a) :=
    Definable.mem_parameter 0 a
  exact model.set_exists (P := fun y => ∃ x, E x a ∧ R x y) (belongs.and relation).ex_first

/-- Typed Cantor diagonalization needs extensionality only for singleton
sets and the sethood of the explicitly constructed diagonal. -/
theorem powerset_not_injects_singletons (a : V) : ¬Injects E (model.powerset a) (model.singletons a) := by
  exact OpenTuring.SetTheory.Membership.powerset_not_injects_singletonImage
    model.set_exists model.pair_unique (model.powerset_spec a) (model.singletons_spec a)

end SetModel
end OpenTuring.Theory.NFU
