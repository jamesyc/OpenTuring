module
public import OpenTuring.Theory.NFU.FixedCodes
public import OpenTuring.SetTheory.Membership.InterpretedGraphs

/-! Raw graph codes for binary classes with a given homogeneous reader.
Every ambient object has a reading. The surjection onto admitted classes
does not collect them in an ambient set or give class comprehension. -/
@[expose] public section
namespace OpenTuring.Theory.NFU.SetModel
open OpenTuring.SetTheory.Arithmetic
open OpenTuring.SetTheory.Membership
open OpenTuring.Logic.FirstOrder.Internal
open NF (Definable)
variable {V : Type u} {S : V → Prop} {E : V → V → Prop} [Nonempty V]
variable (model : SetModel S E)

def RawRelation (code x y : V) : Prop := At model.GraphMembership code x y

theorem rawRelation_defined {n : Nat} {types : Fin n → Int} (code x y : Fin n)
    (same : types x = types y) (result : types code = types x) :
    Definable E types (fun args => model.RawRelation (args code) (args x) (args y)) :=
  Definable.interpretedAt (model.graphMembership_defined 0 1 rfl) code x y same result

theorem rawRelation_parameter_defined (code : V) :
    Definable E (fun _ : Fin 2 => 0)
      (fun args => model.RawRelation code (args 0) (args 1)) :=
  (model.rawRelation_defined (types := fun _ : Fin 3 => 0) 0 1 2 rfl rfl).fix_first code

def fixedRelationOfCode (code : V) : model.FixedRelation :=
  ⟨fun x y => model.RawRelation code x.val y.val,
    fun x y => model.RawRelation code x y,model.rawRelation_parameter_defined code,
    fun _ _ => Iff.rfl⟩

theorem rawRelation_fixed (code : V) (x y : model.FixedPoint) :
    model.RawRelation code x.val y.val ↔
      model.GraphMembership (model.fixedOrderedPair x y).val code := by
  constructor
  · rintro ⟨pair,member,paired⟩
    have same := model.graphOrderedPair_unique paired (model.fixedOrderedPair_spec x y)
    exact same ▸ member
  · intro member
    exact ⟨_,member,model.fixedOrderedPair_spec x y⟩

theorem fixedRelation_code_exists_core (relation : model.FixedRelation) :
    ∃code, model.IsGraphType code ∧ model.fixedRelationOfCode code = relation := by
  obtain ⟨R,defined,reading⟩ := relation.defined
  let predicate := fun pair => ∃x y,
    OrderedPair model.GraphMembership x y pair ∧ R x y
  have pairs : Definable E (fun _ : Fin 3 => 0)
      (fun args => OrderedPair model.GraphMembership (args 1) (args 0) (args 2)) :=
    model.graphOrderedPair_defined 1 0 2 rfl rfl
  have values : Definable E (fun _ : Fin 3 => 0)
      (fun args => R (args 1) (args 0)) := defined.binaryRelation 1 0 rfl
  have described : Definable E (fun _ : Fin 1 => 0) (fun args => predicate (args 0)) :=
    (pairs.and values).ex_first.ex_first
  obtain ⟨code,typeCode,meaning⟩ := model.graph_class_representation_of_definable described
  refine ⟨code,typeCode,FixedRelation.ext ?_⟩
  intro x y
  change model.RawRelation code x.val y.val ↔ relation.holds x y
  rw [model.rawRelation_fixed]
  apply (meaning _ (model.fixedOrderedPair x y).property).trans
  constructor
  · rintro ⟨a,b,pair,holds⟩
    obtain ⟨sameA,sameB⟩ := OpenTuring.Logic.FirstOrder.Internal.orderedPair_injective
      pair (model.fixedOrderedPair_spec x y)
    subst a
    subst b
    exact (reading x y).mpr holds
  · intro holds
    exact ⟨x.val,y.val,model.fixedOrderedPair_spec x y,(reading x y).mp holds⟩

theorem fixedRelationOfCode_surjective_core :
    ∀relation : model.FixedRelation, ∃code, model.fixedRelationOfCode code = relation := by
  intro relation
  obtain ⟨code,_,same⟩ := model.fixedRelation_code_exists_core relation
  exact ⟨code,same⟩

theorem forall_fixedRelation_iff_core (P : model.FixedRelation → Prop) :
    (∀relation, P relation) ↔ ∀code, P (model.fixedRelationOfCode code) := by
  constructor
  · exact fun all code => all _
  · intro all relation
    obtain ⟨code,rfl⟩ := model.fixedRelationOfCode_surjective_core relation
    exact all code

theorem exists_fixedRelation_iff_core (P : model.FixedRelation → Prop) :
    (∃relation, P relation) ↔ ∃code, P (model.fixedRelationOfCode code) := by
  constructor
  · rintro ⟨relation,holds⟩
    obtain ⟨code,rfl⟩ := model.fixedRelationOfCode_surjective_core relation
    exact ⟨code,holds⟩
  · rintro ⟨code,holds⟩
    exact ⟨_,holds⟩

end OpenTuring.Theory.NFU.SetModel
