module
public import OpenTuring.Theory.NFU.Foundation.GraphSyntax
public import OpenTuring.Theory.NFU.GraphCollections

/-! The fixed raw graph formulas read the actual NFU constructions.
The definitions of fixedness and type raising retain their full ambient
quantifiers; no claim of stratification is made for the fixed domain. -/
@[expose] public section
namespace OpenTuring.Theory.NFU.Foundation.GraphSyntax
open FFL FFL.FirstOrder
open OpenTuring.SetTheory.Arithmetic OpenTuring.SetTheory.Membership

variable {V : Type u} [ambient : Tarski.Structure language V]
variable [Tarski.Structure.Eq language V] [Nonempty V]
local notation "S" => setPredicate ambient
local notation "E" => membership ambient
variable (model : NFU.SetModel (setPredicate ambient) (membership ambient))
local instance : _root_.Membership V V := ⟨fun y x => E x y⟩
local instance : Tarski.Structure.Mem language V := ⟨fun _ _ => Iff.rfl⟩

omit [Nonempty V] in
theorem singleton_value (x y : V) : singletonDef.Evalb ![x,y] ↔ model.singleton x = y :=
  (singleton_defines.iff ![x,y]).trans
    ⟨fun spec => model.pair_unique (model.singleton_spec x) spec,
      fun same => same ▸ model.singleton_spec x⟩

omit [Nonempty V] in
theorem singleton_value_defines :
    Defined (fun v : Fin 2 → V => model.singleton (v 0) = v 1) singletonDef :=
  .mk fun v => by simpa only [←Matrix.fun_eq_vec_two] using singleton_value model (v 0) (v 1)

omit [Nonempty V] in
theorem orderedPair_value_defines :
    Defined (fun v : Fin 3 → V => model.orderedPair (v 0) (v 1) = v 2) orderedPairDef :=
  .mk fun v => (orderedPair_defines.iff v).trans
    ⟨fun spec => model.orderedPair_unique (model.orderedPair_spec _ _) spec,
      fun same => same ▸ model.orderedPair_spec _ _⟩

omit [Nonempty V] in
theorem raiseObject_defines (amount : Nat) :
    Defined (fun v : Fin 2 → V => model.raiseObject amount (v 0) = v 1) (raiseObjectDef amount) := by
  induction amount with
  | zero => exact .mk fun _ => by simp [raiseObjectDef, NFU.SetModel.raiseObject]
  | succ amount ih =>
    exact .mk fun _ => by
      simp [raiseObjectDef, NFU.SetModel.raiseObject, ih.iff, (singleton_value_defines model).iff]

omit [Nonempty V] in
theorem pointedCode_defines :
    Defined (fun v : Fin 3 → V => model.pointedCode (v 0) (v 1) = v 2) pointedCodeDef :=
  .mk fun v => by
    simp [pointedCodeDef, NFU.SetModel.pointedCode, (raiseObject_defines model 3).iff,
      (orderedPair_value_defines model).iff]

theorem graphClassMember_defines :
    Defined (fun v : Fin 3 → V => model.GraphClassMember (v 0) (v 1) (v 2)) graphClassMemberDef :=
  .mk fun v => by
    simp [graphClassMemberDef, NFU.SetModel.GraphClassMember, wellFounded_defines.iff,
      bisimilar_defines.iff, (pointedCode_defines model).iff]

theorem graphType_defines :
    Defined (fun v : Fin 3 → V => model.graphType (v 0) (v 1) = v 2) graphTypeDef :=
  .mk fun v => by
    simp [graphTypeDef, set_defines.iff, (graphClassMember_defines model).iff]
    change (S (v 2) ∧ ∀ code, E code (v 2) ↔ model.GraphClassMember (v 0) (v 1) code) ↔ _
    constructor
    · rintro ⟨setResult, meaning⟩
      exact model.extensional (model.graphType_set _ _) setResult
        (fun code => (model.mem_graphType _ _ code).trans (meaning code).symm)
    · intro same
      exact ⟨same ▸ model.graphType_set _ _, fun code => same ▸ model.mem_graphType _ _ code⟩

theorem isGraphType_defines :
    Defined (fun v : Fin 1 → V => model.IsGraphType (v 0)) isGraphTypeDef :=
  .mk fun v => by
    simp [isGraphTypeDef, NFU.SetModel.IsGraphType, wellFounded_defines.iff,
      (graphType_defines model).iff]

theorem graphMembership_defines :
    Defined (fun v : Fin 2 → V => model.GraphMembership (v 0) (v 1)) graphMembershipDef :=
  .mk fun v => by
    simp [graphMembershipDef, NFU.SetModel.GraphMembership, wellFounded_defines.iff,
      graphAt_defines.iff, (graphType_defines model).iff]

theorem graphMembershipGraph_spec_defines :
    Defined (fun v : Fin 1 → V => S (v 0) ∧ RelationGraph E model.GraphMembership (v 0))
      graphMembershipGraphDef :=
  .mk fun v => by
    simp [graphMembershipGraphDef, set_defines.iff, (graphMembership_defines model).iff,
      orderedPair_defines.iff, RelationGraph]
    exact fun _ => Iff.rfl

theorem graphMembershipGraph_defines :
    Defined (fun v : Fin 1 → V => v 0 = model.graphMembershipGraph) graphMembershipGraphDef :=
  .mk fun v => (graphMembershipGraph_spec_defines model |>.iff v).trans (by
    constructor
    · rintro ⟨setGraph, meaning⟩
      exact model.extensional setGraph model.graphMembership_graph_exists.choose_spec.1
        (fun p => (meaning p).trans (model.graphMembershipGraph_spec p).symm)
    · rintro same
      exact same ▸ ⟨model.graphMembership_graph_exists.choose_spec.1, model.graphMembershipGraph_spec⟩)

theorem graphRaise_defines :
    Defined (fun v : Fin 2 → V => model.graphRaise (v 0) = v 1) graphRaiseDef :=
  .mk fun v => by
    simp [graphRaiseDef, NFU.SetModel.graphRaise, (graphMembershipGraph_defines model).iff,
      (graphType_defines model).iff]

theorem graphFixed_defines :
    Defined (fun v : Fin 1 → V => model.GraphFixed (v 0)) graphFixedDef :=
  .mk fun v => by
    simp [graphFixedDef, NFU.SetModel.GraphFixed, (isGraphType_defines model).iff,
      (graphRaise_defines model).iff]

end OpenTuring.Theory.NFU.Foundation.GraphSyntax
