module

public import OpenTuring.SetTheory.Graphs.Homogeneous
public import OpenTuring.Logic.StratifiedDefinitions.FunctionSubstitution
public import OpenTuring.SetTheory.Membership.Bisimulation

/-! Stratified formulas and represented witnesses for graph bisimulation.
The graph-construction capability is shared by NF and NFU; none of these
lemmas uses extensionality for arbitrary objects or an Infinity axiom.
-/

@[expose] public section
namespace OpenTuring.Theory.NF
open OpenTuring.SetTheory.Arithmetic
open OpenTuring.SetTheory.Membership
variable {V : Type u} {E : V → V → Prop}

namespace Definable
variable [Nonempty V] {n : Nat} {types : Fin n → Int}

theorem backForth (left right bridge x y : Fin n)
    (same : types x = types y)
    (leftLevel : types left = types x + 3)
    (rightLevel : types right = types x + 3)
    (bridgeLevel : types bridge = types x + 3) :
    Definable E types (fun args => BackForth (At E (args left))
      (At E (args right)) (At E (args bridge)) (args x) (args y)) := by
  let inner : Fin (n+1) → Int := Fin.cases (types x) types
  let deeper : Fin (n+2) → Int := Fin.cases (types x) inner
  have leftEdge : Definable E inner
      (fun args => At E (args left.succ) (args 0) (args x.succ)) :=
    graphAt left.succ 0 x.succ rfl (by simpa [inner] using leftLevel)
  have rightMatch : Definable E deeper
      (fun args => At E (args right.succ.succ) (args 0) (args y.succ.succ)) :=
    graphAt right.succ.succ 0 y.succ.succ (by simpa [deeper, inner] using same)
      (by simpa [deeper, inner] using rightLevel)
  have firstBridge : Definable E deeper
      (fun args => At E (args bridge.succ.succ) (args (0 : Fin (n+1)).succ) (args 0)) :=
    graphAt bridge.succ.succ (0 : Fin (n+1)).succ 0 rfl
      (by change types bridge = types x + 3; exact bridgeLevel)
  have forth := (leftEdge.imp (rightMatch.and firstBridge).ex_first).all_first
  have rightEdge : Definable E inner
      (fun args => At E (args right.succ) (args 0) (args y.succ)) :=
    graphAt right.succ 0 y.succ (by simpa [inner] using same)
      (by simpa [inner] using rightLevel)
  have leftMatch : Definable E deeper
      (fun args => At E (args left.succ.succ) (args 0) (args x.succ.succ)) :=
    graphAt left.succ.succ 0 x.succ.succ rfl
      (by simpa [deeper, inner] using leftLevel)
  have secondBridge : Definable E deeper
      (fun args => At E (args bridge.succ.succ) (args 0) (args (0 : Fin (n+1)).succ)) :=
    graphAt bridge.succ.succ 0 (0 : Fin (n+1)).succ rfl
      (by simpa [deeper, inner] using bridgeLevel)
  have back := (rightEdge.imp (leftMatch.and secondBridge).ex_first).all_first
  exact forth.and back

theorem bisimulation (left right bridge : Fin n)
    (rightLevel : types right = types left) (bridgeLevel : types bridge = types left) :
    Definable E types (fun args =>
      Bisimulation (At E (args left)) (At E (args right)) (At E (args bridge))) := by
  let t := types left - 3
  let inner : Fin (n+2) → Int := Fin.cases t (Fin.cases t types)
  have edge : Definable E inner
      (fun args => At E (args bridge.succ.succ) (args (0 : Fin (n+1)).succ) (args 0)) :=
    graphAt bridge.succ.succ (0 : Fin (n+1)).succ 0 rfl (by
      simp only [inner, Fin.cases_succ, Fin.cases_zero]
      dsimp only [t]
      omega)
  have matching : Definable E inner
      (fun args => BackForth (At E (args left.succ.succ))
        (At E (args right.succ.succ)) (At E (args bridge.succ.succ))
        (args (0 : Fin (n+1)).succ) (args 0)) :=
    backForth left.succ.succ right.succ.succ bridge.succ.succ
      (0 : Fin (n+1)).succ 0 rfl
      (by change types left = (types left - 3) + 3; omega)
      (by change types right = (types left - 3) + 3; omega)
      (by change types bridge = (types left - 3) + 3; omega)
  exact (edge.imp matching).all_first.all_first

theorem bisimilar (left right x y : Fin n)
    (same : types x = types y) (leftLevel : types left = types x + 3)
    (rightLevel : types right = types x + 3) :
    Definable E types (fun args => Bisimilar E (args left) (args right) (args x) (args y)) := by
  let inner : Fin (n+1) → Int := Fin.cases (types x + 3) types
  have valid : Definable E inner (fun args => Bisimulation
      (At E (args left.succ)) (At E (args right.succ)) (At E (args 0))) :=
    bisimulation left.succ right.succ 0 (by simp [inner, leftLevel, rightLevel])
      (by simp [inner, leftLevel])
  have roots : Definable E inner
      (fun args => At E (args 0) (args x.succ) (args y.succ)) :=
    graphAt 0 x.succ y.succ (by simpa [inner] using same) rfl
  exact (valid.and roots).ex_first

theorem internallyWellFounded (graph : Fin n) :
    Definable E types (fun args => InternallyWellFounded E (At E (args graph))) := by
  let t := types graph - 3
  let withSet : Fin (n+1) → Int := Fin.cases (t + 1) types
  let withPoint : Fin (n+2) → Int := Fin.cases t withSet
  let withOther : Fin (n+3) → Int := Fin.cases t withPoint
  have pointMember : Definable E withPoint
      (fun args => E (args 0) (args (0 : Fin (n+1)).succ)) := mem 0 (0 : Fin (n+1)).succ rfl
  have otherMember : Definable E withOther
      (fun args => E (args 0) (args (0 : Fin (n+1)).succ.succ)) :=
    mem 0 (0 : Fin (n+1)).succ.succ rfl
  have predecessor : Definable E withOther
      (fun args => At E (args graph.succ.succ.succ)
        (args 0) (args (0 : Fin (n+2)).succ)) :=
    graphAt graph.succ.succ.succ 0 (0 : Fin (n+2)).succ rfl (by
      simp [withOther, withPoint, withSet, t])
  have minimum := (pointMember.and (otherMember.imp predecessor.not).all_first).ex_first
  exact (pointMember.ex_first.imp minimum).all_first

theorem bisimilar_parameters (left right : V) (x y : Fin n) (same : types x = types y) :
    Definable E types (fun args => Bisimilar E left right (args x) (args y)) := by
  let inner : Fin (n+2) → Int := Fin.cases (types x + 3) (Fin.cases (types x + 3) types)
  have body : Definable E inner
      (fun args => Bisimilar E (args 0) (args 1) (args x.succ.succ) (args y.succ.succ)) :=
    bisimilar 0 1 x.succ.succ y.succ.succ
      (by change types x = types y; exact same) rfl rfl
  exact (body.fix_first left |>.fix_first right).congr (fun _ => Iff.rfl)

end Definable

namespace HomogeneousGraphs
variable (model : HomogeneousGraphs E)
include model

theorem bisimilar_refl (relation x : V) : Bisimilar E relation relation x x := by
  letI := model.nonempty
  obtain ⟨bridge, spec⟩ := model.relationGraph_exists (R := Eq)
    (Definable.eq (types := fun _ : Fin 2 => 0) 0 1 rfl)
  have valid := (Bisimulation.identity (At E relation)).congr
    (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) (fun _ _ => (spec.value model.pair_exists).symm)
  exact ⟨bridge, valid, (spec.value model.pair_exists).mpr rfl⟩

theorem bisimilar_symm {left right x y : V} (related : Bisimilar E left right x y) :
    Bisimilar E right left y x := by
  letI := model.nonempty
  obtain ⟨bridge, valid, roots⟩ := related
  obtain ⟨inverse, spec⟩ := model.relationGraph_exists (R := fun a b => At E bridge b a)
    (Definable.graph_parameter (types := fun _ : Fin 2 => 0) 1 0 rfl bridge)
  have inverseValid := valid.converse.congr (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl)
    (fun _ _ => (spec.value model.pair_exists).symm)
  exact ⟨inverse, inverseValid, (spec.value model.pair_exists).mpr roots⟩

theorem bisimilar_trans {left middle right x y z : V}
    (first : Bisimilar E left middle x y) (second : Bisimilar E middle right y z) :
    Bisimilar E left right x z := by
  letI := model.nonempty
  obtain ⟨bridge₁, valid₁, roots₁⟩ := first
  obtain ⟨bridge₂, valid₂, roots₂⟩ := second
  have one : Definable E (fun _ : Fin 3 => 0)
      (fun args => At E bridge₁ (args 1) (args 0)) :=
    Definable.graph_parameter 1 0 rfl bridge₁
  have two : Definable E (fun _ : Fin 3 => 0)
      (fun args => At E bridge₂ (args 0) (args 2)) :=
    Definable.graph_parameter 0 2 rfl bridge₂
  obtain ⟨bridge, spec⟩ := model.relationGraph_exists
    (R := fun a c => ∃ b, At E bridge₁ a b ∧ At E bridge₂ b c) (one.and two).ex_first
  have valid := (valid₁.compose valid₂).congr (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl)
    (fun _ _ => (spec.value model.pair_exists).symm)
  exact ⟨bridge, valid, (spec.value model.pair_exists).mpr ⟨y, roots₁, roots₂⟩⟩

end HomogeneousGraphs
end OpenTuring.Theory.NF
