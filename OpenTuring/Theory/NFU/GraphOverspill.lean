module

public import OpenTuring.Theory.NFU.CantorianRanks

/-! Represented properties true on all fixed graph types hold at a nonfixed
type above every fixed rank. This is the rank argument used to assemble
coherent class witnesses; it asserts no external well-foundedness.
-/
@[expose] public section
namespace OpenTuring.Theory.NFU.SetModel
open OpenTuring.SetTheory.Membership
open NF (Definable)
variable {V : Type u} {S : V → Prop} {E : V → V → Prop} [Nonempty V]
variable (model : SetModel S E) (cs : OpenTuring.SetTheory.Cantorian.Axiom E)
include cs

theorem graph_fixed_rank_below_nonfixed {x y : V} (fixedX : model.GraphFixed x)
    (typeY : model.IsGraphType y) (nonfixed : ¬model.GraphFixed y) : model.GraphRankLt x y := by
  rcases model.graphRank_dichotomy y x with before | after
  · exact (nonfixed (model.graphRank_initial cs fixedX typeY before)).elim
  · exact after

theorem graph_overspill {P : V → Prop}
    (defined : Definable E (fun _ : Fin 1 => 0) (fun args => P (args 0)))
    (onFixed : ∀ x, model.GraphFixed x → P x) :
    ∃ point, model.IsGraphType point ∧ ¬model.GraphFixed point ∧ P point ∧
      ∀ x, model.GraphFixed x → model.GraphRankLt x point := by
  classical
  obtain ⟨collection, _, members⟩ := model.set_exists (P := fun x => model.IsGraphType x ∧ P x)
    ((model.isGraphType_defined (fun _ => 0) 0).and defined)
  have escapes : ∃ point, E point collection ∧ ¬model.GraphFixed point := by
    apply Classical.byContradiction
    intro none
    apply model.graph_fixed_not_represented
    refine ⟨collection, fun x => ?_⟩
    constructor
    · intro member
      apply Classical.byContradiction
      intro nonfixed
      exact none ⟨x, member, nonfixed⟩
    · intro fixed
      exact (members x).mpr ⟨fixed.1, onFixed x fixed⟩
  obtain ⟨point, member, nonfixed⟩ := escapes
  obtain ⟨typePoint, property⟩ := (members point).mp member
  exact ⟨point, typePoint, nonfixed, property,
    fun x fixed => model.graph_fixed_rank_below_nonfixed cs fixed typePoint nonfixed⟩

/-- A homogeneous relation with a witness on every fixed rank segment has
one raw graph-type witness for all fixed arguments simultaneously. -/
theorem graph_bounded_witness {R : V → V → Prop}
    (defined : Definable E (fun _ : Fin 2 => 0) (fun args => R (args 0) (args 1)))
    (bounded : ∀ bound, model.GraphFixed bound → ∃ witness, model.IsGraphType witness ∧
      ∀ x, model.IsGraphType x → model.GraphRankLt x bound → R x witness) :
    ∃ witness, model.IsGraphType witness ∧ ∀ x, model.GraphFixed x → R x witness := by
  let Good : V → Prop := fun bound => ∃ witness, model.IsGraphType witness ∧
    ∀ x, model.IsGraphType x → model.GraphRankLt x bound → R x witness
  have typeX : Definable E (fun _ : Fin 3 => 0) (fun args => model.IsGraphType (args 0)) :=
    model.isGraphType_defined _ 0
  have below : Definable E (fun _ : Fin 3 => 0)
      (fun args => model.GraphRankLt (args 0) (args 2)) := model.graphRankLt_defined 0 2 rfl
  have property : Definable E (fun _ : Fin 3 => 0) (fun args => R (args 0) (args 1)) := by
    have h := defined.rename (fun _ : Fin 3 => 0) (Fin.cases 0 (fun _ => 1)) (fun _ => rfl)
    exact h.congr (fun _ => Iff.rfl)
  have goodDefined : Definable E (fun _ : Fin 1 => 0) (fun args => Good (args 0)) :=
    ((model.isGraphType_defined (fun _ : Fin 2 => 0) 0).and
      (typeX.imp (below.imp property)).all_first).ex_first
  obtain ⟨bound, _, _, ⟨witness, typeWitness, good⟩, beyond⟩ :=
    model.graph_overspill cs goodDefined bounded
  exact ⟨witness, typeWitness, fun x fixed => good x fixed.1 (beyond x fixed)⟩

end OpenTuring.Theory.NFU.SetModel
