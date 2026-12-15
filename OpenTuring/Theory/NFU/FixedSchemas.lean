module
public import OpenTuring.Theory.NFU.TraceReaders
public import OpenTuring.Theory.NFU.RankMinimum
public import OpenTuring.SetTheory.Membership.Formulas

/-! Separation and partial Replacement on the fixed graph-type domain.
The ambient relation may have nonfixed values. Projection first restricts
its domain to inputs with fixed values; least-rank values are then fixed by
rank initiality. Neither totality nor ambient uniqueness is assumed. -/
@[expose] public section
namespace OpenTuring.Theory.NFU.SetModel
open OpenTuring.SetTheory.Membership
open OpenTuring.SetTheory.Cantorian
open OpenTuring.Logic.Membership
open NF (Definable)
variable {V : Type u} {S : V → Prop} {E R : V → V → Prop} [Nonempty V]
variable (model : SetModel S E)

def GraphLeastValue (R : V → V → Prop) (x y : V) : Prop :=
  model.IsGraphType y ∧ R x y ∧
    ∀z, model.IsGraphType z → R x z → model.GraphRankLe y z

theorem graphLeastValue_defined
    (relation : Definable E (fun _ : Fin 2 => 0) (fun args => R (args 0) (args 1))) :
    Definable E (fun _ : Fin 2 => 0) (fun args => model.GraphLeastValue R (args 0) (args 1)) := by
  have universal : Definable E (fun _ : Fin 3 => 0) (fun args =>
      model.IsGraphType (args 0) → R (args 1) (args 0) → model.GraphRankLe (args 2) (args 0)) :=
    (model.isGraphType_defined _ 0).imp ((relation.binaryRelation 1 0 rfl).imp
      (model.graphRankLe_defined 2 0 rfl))
  exact (model.isGraphType_defined _ 1).and (relation.and universal.all_first)

theorem graphLeastValue_exists
    (relation : Definable E (fun _ : Fin 2 => 0) (fun args => R (args 0) (args 1)))
    {x value : V} (typeValue : model.IsGraphType value) (hasValue : R x value) :
    ∃minimal, model.GraphLeastValue R x minimal := by
  have defined := (model.isGraphType_defined (fun _ : Fin 1 => 0) 0).and (relation.fix_first x)
  obtain ⟨source,_,spec⟩ := model.set_exists
    (P := fun y => model.IsGraphType y ∧ R x y) defined
  obtain ⟨minimal,member,least⟩ := model.graphRank_minimum source
    (fun y hy => ((spec y).mp hy).1) ⟨value,(spec value).mpr ⟨typeValue,hasValue⟩⟩
  obtain ⟨typeMinimal,related⟩ := (spec minimal).mp member
  exact ⟨minimal,typeMinimal,related,fun z hz rz => least z ((spec z).mpr ⟨hz,rz⟩)⟩

variable (cs : Axiom E)
include cs

theorem fixed_separation : Separation model.FixedMembership model.FixedDefinable := by
  intro r defined source anchor
  obtain ⟨R,relation,reading⟩ := defined
  have inside : Definable E (fun _ : Fin 1 => 0)
      (fun args => model.GraphMembership (args 0) source.val) :=
    ((model.graphMembership_defined (types := fun _ : Fin 2 => 0) 1 0 rfl).fix_first source.val)
  have property : Definable E (fun _ : Fin 1 => 0) (fun args => R (args 0) anchor.val) :=
    (relation.binaryRelation (types := fun _ : Fin 2 => 0) 1 0 rfl).fix_first anchor.val
  obtain ⟨selected,_,spec⟩ := model.set_exists
    (P := fun x => model.GraphMembership x source.val ∧ R x anchor.val) (inside.and property)
  have fixed : ∀x, E x selected → model.GraphFixed x := by
    intro x member
    exact model.fixed_member (fun a => model.graph_stable_fixed cs (source := a)) source.property
      ((spec x).mp member).1
  obtain ⟨result,resultFixed,members⟩ := model.graph_glue_fixed fixed
  refine ⟨⟨result,resultFixed⟩,?_⟩
  intro x
  exact (members x.val).trans ((spec x.val).trans
    (and_congr Iff.rfl (reading x anchor).symm))

theorem fixed_replacement : Replacement model.FixedMembership model.FixedDefinable := by
  intro r defined unique source
  obtain ⟨R,relation,reading⟩ := defined
  obtain ⟨domain,_,domainSpec⟩ := model.graph_projection cs
    (R := fun y x => R x y) (relation.binaryRelation 1 0 rfl)
  have inside : Definable E (fun _ : Fin 2 => 0)
      (fun args => model.GraphMembership (args 0) source.val) :=
    ((model.graphMembership_defined (types := fun _ : Fin 2 => 0) 1 0 rfl).fix_first source.val).unaryPredicate
      (P := fun x => model.GraphMembership x source.val) 0
  have domainDefined : Definable E (fun _ : Fin 2 => 0) (fun args => E (args 0) domain) :=
    Definable.mem_parameter 0 domain
  obtain ⟨range,_,rangeSpec⟩ := model.set_exists
    (P := fun y => ∃x, model.GraphMembership x source.val ∧ E x domain ∧ model.GraphLeastValue R x y)
    (inside.and (domainDefined.and (model.graphLeastValue_defined relation))).ex_first
  have fixed : ∀y, E y range → model.GraphFixed y := by
    intro y member
    obtain ⟨x,inSource,inDomain,least⟩ := (rangeSpec y).mp member
    have fixedX := model.fixed_member (fun a => model.graph_stable_fixed cs (source := a))
      source.property inSource
    obtain ⟨value,fixedValue,related⟩ := (domainSpec x fixedX).mp inDomain
    exact model.graphRank_initial cs fixedValue least.1 (least.2.2 value fixedValue.1 related)
  obtain ⟨result,resultFixed,members⟩ := model.graph_glue_fixed fixed
  refine ⟨⟨result,resultFixed⟩,?_⟩
  intro y
  apply (members y.val).trans
  apply (rangeSpec y.val).trans
  constructor
  · rintro ⟨x,inSource,_,least⟩
    have fixedX := model.fixed_member (fun a => model.graph_stable_fixed cs (source := a))
      source.property inSource
    exact ⟨⟨x,fixedX⟩,inSource,(reading ⟨x,fixedX⟩ y).mpr least.2.1⟩
  · rintro ⟨x,inSource,related⟩
    have rawRelated := (reading x y).mp related
    obtain ⟨minimal,least⟩ := model.graphLeastValue_exists relation y.property.1 rawRelated
    have fixedMinimal := model.graphRank_initial cs y.property least.1
      (least.2.2 y.val y.property.1 rawRelated)
    have same : minimal = y.val := congrArg Subtype.val
      (unique x ⟨minimal,fixedMinimal⟩ y ((reading x ⟨minimal,fixedMinimal⟩).mpr least.2.1) related)
    exact ⟨x.val,inSource,(domainSpec x.val x.property).mpr ⟨y.val,y.property,rawRelated⟩,
      same ▸ least⟩

theorem fixed_schemas : Schemas model.FixedMembership model.FixedDefinable :=
  ⟨model.fixed_separation cs,model.fixed_replacement cs⟩

theorem fixed_pure_defined {r : model.FixedPoint → model.FixedPoint → Prop}
    (defined : PureBinary model.FixedMembership r) : model.FixedDefinable r := by
  obtain ⟨n,p,env,meaning⟩ := defined.to_scoped model.fixedEmpty
  obtain ⟨R,relation,reading⟩ := model.fixed_formula_defined cs p (fun i => env i)
  refine ⟨R,relation,?_⟩
  intro x y
  apply (meaning x y).symm.trans
  apply (p.eval_iff_eval model.FixedMembership
    (Fin.cases x (Fin.cases y (fun i => env i)))
    (pushValue (pushValue env y) x) ?_).symm.trans
  · exact reading x y
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · refine Fin.cases ?_ (fun _ => ?_) j <;> rfl

theorem fixed_pureSchemas : Schemas model.FixedMembership (PureBinary model.FixedMembership) :=
  (model.fixed_schemas cs).restrict
    (fun _ => model.fixed_pure_defined cs) (fun _ => model.fixed_pure_defined cs)

end OpenTuring.Theory.NFU.SetModel
