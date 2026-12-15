module
public import OpenTuring.Theory.NF.FiniteOperations
public import OpenTuring.Theory.NF.RelationImage
public import OpenTuring.SetTheory.Membership.ImagePair

/-! A homogeneous ordered pair from a homogeneous definable relation that is
total, injective on inputs, and omits one point. Every image and pair set is
constructed by stratified comprehension. The existence of the input relation
is an explicit prerequisite, not part of the NF model definition. -/
@[expose] public section

namespace OpenTuring.Theory.NF
open OpenTuring.SetTheory.Membership

variable {V : Type u} {E R : V → V → Prop}

namespace Definable

theorem imagePair {n : Nat} {types : Fin n → Int} [Nonempty V]
    (relation : Definable E (fun _ : Fin 2 => 0) (fun args => R (args 0) (args 1)))
    (marker : V) (left right pair : Fin n)
    (first : types left = types right) (second : types pair = types left) :
    Definable E types (fun args => ImagePair E R marker (args left) (args right) (args pair)) := by
  let t := types left - 1
  let innerLeft : Fin (n+2) → Int := Fin.cases t (Fin.cases t types)
  have leftMember : Definable E innerLeft
      (fun args => E (args 0) (args left.succ.succ)) :=
    mem 0 left.succ.succ (by change types left - 1 + 1 = types left; omega)
  have leftImage : Definable E innerLeft
      (fun args => RelationImage E R (args 0) (args (0 : Fin (n+1)).succ)) :=
    relation.relationImage 0 (0 : Fin (n+1)).succ rfl
  have leftCase := (leftMember.and leftImage).ex_first
  let innerRight : Fin (n+3) → Int := Fin.cases t innerLeft
  have rightMember : Definable E innerRight
      (fun args => E (args (0 : Fin (n+2)).succ) (args right.succ.succ.succ)) :=
    mem (0 : Fin (n+2)).succ right.succ.succ.succ
      (by change types left - 1 + 1 = types right; omega)
  have rightImage : Definable E innerRight
      (fun args => RelationImage E R (args (0 : Fin (n+2)).succ) (args 0)) :=
    relation.relationImage (0 : Fin (n+2)).succ 0 rfl
  have tag : Definable E innerRight
      (fun args => Adjoin E (args 0) marker (args (0 : Fin (n+1)).succ.succ)) :=
    adjoin_parameter 0 (0 : Fin (n+1)).succ.succ rfl marker
  have rightCase := (rightMember.and (rightImage.and tag)).ex_first.ex_first
  have inPair : Definable E (Fin.cases t types)
      (fun args => E (args 0) (args pair.succ)) :=
    mem 0 pair.succ (by change types left - 1 + 1 = types pair; omega)
  exact (inPair.iff (leftCase.or rightCase)).all_first

end Definable

namespace SetModel
variable (model : SetModel E)
include model

theorem imagePair_exists
    (relation : Definable E (fun _ : Fin 2 => 0) (fun args => R (args 0) (args 1)))
    (marker left right : V) : ∃ pair, ImagePair E R marker left right pair := by
  letI := model.nonempty
  let types : Fin 2 → Int := fun _ => 0
  have leftMember : Definable E types (fun args => E (args 0) left) :=
    Definable.mem_parameter 0 left
  have leftImage : Definable E types (fun args => RelationImage E R (args 0) (args 1)) :=
    relation.relationImage 0 1 rfl
  have leftCase := (leftMember.and leftImage).ex_first
  have rightMember : Definable E (fun _ : Fin 3 => 0) (fun args => E (args 1) right) :=
    Definable.mem_parameter 1 right
  have rightImage : Definable E (fun _ : Fin 3 => 0)
      (fun args => RelationImage E R (args 1) (args 0)) := relation.relationImage 1 0 rfl
  have tag : Definable E (fun _ : Fin 3 => 0)
      (fun args => Adjoin E (args 0) marker (args 2)) := Definable.adjoin_parameter 0 2 rfl marker
  have rightCase := (rightMember.and (rightImage.and tag)).ex_first.ex_first
  have predicate : Definable E (fun _ : Fin 1 => 0)
      (fun args => (∃ a, E a left ∧ RelationImage E R a (args 0)) ∨
        (∃ b image, E b right ∧ RelationImage E R b image ∧ Adjoin E image marker (args 0))) :=
    leftCase.or rightCase
  exact predicate.set_exists model

/-- The chosen pair is an actual NF set, with a homogeneous defining formula. -/
theorem homogeneousPair_exists
    (relation : Definable E (fun _ : Fin 2 => 0) (fun args => R (args 0) (args 1)))
    (total : ∀ x, ∃ y, R x y) (unique : ∀ x z y, R x y → R z y → x = z)
    (marker : V) (omitted : ∀ x, ¬R x marker) :
    ∃ pair : V → V → V,
      (∀ {x y x' y'}, pair x y = pair x' y' → x = x' ∧ y = y') ∧
      Definable E (fun _ : Fin 3 => 0) (fun args => pair (args 0) (args 1) = args 2) := by
  classical
  letI := model.nonempty
  let pair : V → V → V := fun x y => (model.imagePair_exists relation marker x y).choose
  have spec (x y : V) : ImagePair E R marker x y (pair x y) :=
    (model.imagePair_exists relation marker x y).choose_spec
  refine ⟨pair, ?_, ?_⟩
  · intro x y x' y' same
    exact (spec x y).injective model.extensional (model.relationImage_exists relation)
      model.adjoin_exists total unique omitted (same.symm ▸ spec x' y')
  · have defined : Definable E (fun _ : Fin 3 => 0)
        (fun args => ImagePair E R marker (args 0) (args 1) (args 2)) :=
      relation.imagePair marker 0 1 2 rfl rfl
    apply defined.congr
    intro args
    exact ⟨fun h => (spec (args 0) (args 1)).unique model.extensional h,
      fun same => same ▸ spec (args 0) (args 1)⟩

/-- A represented universal injection omitting a point supplies the prerequisite. -/
theorem homogeneousPair_of_universeInjection {universalSet graph marker : V}
    (universal : ∀ x, E x universalSet) (injection : Injection E universalSet universalSet graph)
    (omitted : ∀ x, ¬OpenTuring.SetTheory.Arithmetic.At E graph x marker) :
    ∃ pair : V → V → V,
      (∀ {x y x' y'}, pair x y = pair x' y' → x = x' ∧ y = y') ∧
      Definable E (fun _ : Fin 3 => 0) (fun args => pair (args 0) (args 1) = args 2) := by
  letI := model.nonempty
  have relation : Definable E (fun _ : Fin 2 => 0)
      (fun args => OpenTuring.SetTheory.Arithmetic.At E graph (args 0) (args 1)) :=
    Definable.graph_parameter 0 1 rfl graph
  apply model.homogeneousPair_exists relation _ injection.unique marker omitted
  intro x
  obtain ⟨y, value, _⟩ := injection.functionOn.1 x (universal x)
  exact ⟨y, value⟩

end SetModel
end OpenTuring.Theory.NF
