module
public import OpenTuring.SetTheory.Classes.RelativeConstructibleReflection
public import OpenTuring.FirstOrder.MembershipFragment
public import OpenTuring.SetTheory.Choice.OrdinalSelector
public import OpenTuring.Theory.I0.Iteration.Ultrapower.UltrapowerLogic
public import Foundation.FirstOrder.SetTheory.BST.BST
public import Foundation.FirstOrder.SetTheory.Basic.Model
public import Foundation.FirstOrder.SetTheory.FunctionSet
public import Foundation.FirstOrder.SetTheory.Ordinal
public import Foundation.FirstOrder.SetTheory.ZF.Basic
public import Foundation.FirstOrder.Tarski.Basic
public import OpenTuring.Store
public import OpenTuring.SetTheory.Classes.RelativeConstructibleSemantics
public import OpenTuring.SetTheory.Coding.SetAssignments
public import OpenTuring.SetTheory.Classes.RelativeConstructibleClosure
public import OpenTuring.Theory.I0.Iteration.Ultrapower.DerivedUltrafilter
public import OpenTuring.SetTheory.Classes.FiniteConstructibleSubsets
public import Init.Core
public import Init.Data.Fin.Basic
public import Init.Data.Fin.Lemmas
public import Mathlib.Order.Defs.LinearOrder

public section

open OpenTuring.SetTheory.Classes (class_mem relativeConstructibleStage stages_subset)

open OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Classes (ConstructiblePoint RelativeStage includeStage class_set_stage)

namespace OpenTuring.Theory.I0.Iteration

open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.FirstOrder.MembershipFragment (Formula)
open OpenTuring.SetTheory.Coding.SetAssignments (at_iff_mem_kpair)

open OpenTuring.SetTheory.RelativeHierarchy

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] {X : V}
variable [(ConstructiblePoint X)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

local notation "Point" => ConstructiblePoint X
local notation "C" => (fun (x y : Point) => x ∈ y)

theorem definable_witness_on_large {U : V} (filter : UltrafilterOn X U) (P : Point → Point → Prop)
    (F : Point → Point) (defined : ℒₛₑₜ-function₁ F) (valid : Large U (fun t => P t (F t))) :
    ∃ g : Representative X, Large U (fun t => P t (g.value t)) := by
  obtain ⟨A, inU, trueOn⟩ := valid
  refine ⟨Representative.ofDefinable F defined, A, inU, fun t member => ?_⟩
  change P t ((Representative.ofDefinable F defined).value t)
  rw [Representative.ofDefinable_value F defined t ((filter.2.1 A inU).1 t.val member)]
  exact trueOn t member

/-- Ordinal witnesses can always be selected in the constructible
class by taking the least one. This uses no choice axiom in that class. -/
theorem ordinal_witness_on_large {U : V} (filter : UltrafilterOn X U) (P : Point → Point → Prop)
    (defined : ℒₛₑₜ-relation P) (available : Large U (fun t => ∃ y, IsOrdinal y ∧ P t y)) :
    ∃ g : Representative X, Large U (fun t => IsOrdinal (g.value t) ∧ P t (g.value t)) := by
  obtain ⟨F, graph, reads⟩ := OpenTuring.SetTheory.Choice.definable_ordinal_selector P defined
  apply definable_witness_on_large filter (fun t y => IsOrdinal y ∧ P t y) F graph
  exact large_mono available fun t witness => by
    have chosen := (reads t).resolve_right (fun h => h.1 witness)
    exact ⟨chosen.1, chosen.2.1⟩

omit [Point↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
private theorem ranges_in_stage {n : Nat} (v : Fin n → Representative X) :
    ∃ α : Ordinal V, ∀ i, range (v i).graph.val ⊆ relativeConstructibleStage X (α : V) := by
  induction n with
  | zero => exact ⟨⊥, fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨a, tail⟩ := ih (fun i => v i.succ)
    obtain ⟨b, head⟩ := class_set_stage (X := X) (A := range (v 0).graph.val) fun y hy => by
      obtain ⟨t, edge⟩ := mem_range_iff.mp hy
      exact graph_value_in_class (v 0).graph ((at_iff_mem_kpair _ t y).mpr edge)
    refine ⟨max a b, fun i => ?_⟩
    cases i using Fin.cases with
    | zero => exact subset_trans head (stages_subset X (le_max_right a b))
    | succ i => exact subset_trans (tail i) (stages_subset X (le_max_left a b))

omit [Point↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
/-- For each fixed formula and finite vector of representatives, one
constructible stage contains witnesses at every point that has one. -/
theorem pointwise_witness_stage {n : Nat} (φ : Formula (n + 1)) (v : Fin n → Representative X) :
    ∃ β : Ordinal V, ∀ t : Point, t.val ∈ X →
      (∃ a : Point, φ.eval C (Fin.cases a (fun i => (v i).value t))) →
      ∃ a : RelativeStage X β, φ.eval C (Fin.cases (includeStage X β a) (fun i => (v i).value t)) := by
  obtain ⟨α, bound⟩ := ranges_in_stage v
  obtain ⟨β, _, witnesses⟩ := OpenTuring.SetTheory.Classes.exists_witness_stage X α
    (OpenTuring.FirstOrder.MembershipFragment.toFormula φ)
  simp only [OpenTuring.FirstOrder.MembershipFragment.toFormula_eval] at witnesses
  refine ⟨β, fun t inside possible => ?_⟩
  let params (i : Fin n) : RelativeStage X α := by
    let f := v i
    have entry := (f.value_at t (f.value t) inside).mp rfl
    have inRange : (f.value t).val ∈ range f.graph.val :=
      mem_range_iff.mpr ⟨t.val, (at_iff_mem_kpair _ _ _).mp entry⟩
    exact ⟨(f.value t).val, bound i _ inRange⟩
  have agrees : includeStage X α ∘ params = fun i => (v i).value t := funext fun _ => Subtype.ext rfl
  obtain ⟨a, valid⟩ := witnesses params (agrees.symm ▸ possible)
  exact ⟨a, agrees ▸ valid⟩

theorem pointwise_definable {n : Nat} (φ : Formula n) (v : Fin n → Representative X) :
    ℒₛₑₜ-predicate fun t : Point => φ.eval C (fun i => (v i).value t) := by
  have base : Defined (fun env : Fin n → Point => φ.eval C env) (OpenTuring.FirstOrder.MembershipFragment.toFormula φ) :=
    .mk (OpenTuring.FirstOrder.MembershipFragment.toFormula_eval φ)
  let values (i : Fin n) (g : Fin 1 → Point) := (v i).value (g 0)
  have parts (i : Fin n) : (ℒₛₑₜ).DefinableFunction (values i) := (v i).value_defined
  exact Definable.substitution (f := values) base.to_definable parts

theorem pointwise_witness_definable {n : Nat} (φ : Formula (n + 1)) (v : Fin n → Representative X) :
    ℒₛₑₜ-relation fun t y : Point => φ.eval C (Fin.cases y (fun i => (v i).value t)) := by
  have base : Defined (fun env : Fin (n + 1) → Point => φ.eval C env) (OpenTuring.FirstOrder.MembershipFragment.toFormula φ) :=
    .mk (OpenTuring.FirstOrder.MembershipFragment.toFormula_eval φ)
  let values (i : Fin (n + 1)) (g : Fin 2 → Point) : Point :=
    (Fin.cases (motive := fun _ => Point) (g 1) (fun j => (v j).value (g 0))) i
  have parts (i : Fin (n + 1)) : (ℒₛₑₜ).DefinableFunction (values i) := by
    cases i using Fin.cases with
    | zero => exact DefinableFunction.projection 1
    | succ i =>
      letI := (v i).value_defined
      exact DefinableFunction₁.comp (DefinableFunction.projection 0)
  exact Definable.substitution (f := values) base.to_definable parts

omit [Point↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
private theorem values_cons {n : Nat} (a : Representative X) (v : Fin n → Representative X) (t : Point) :
    (fun i : Fin (n + 1) => ((Fin.cases (motive := fun _ => Representative X) a v) i).value t) =
      Fin.cases (a.value t) (fun i => (v i).value t) := by
  funext i
  cases i using Fin.cases <;> rfl

omit [Point↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
private theorem quotients_cons {U : V} (filter : UltrafilterOn X U) {n : Nat}
    (a : Representative X) (v : Fin n → Representative X) :
    (fun i : Fin (n + 1) => ofRepresentative filter ((Fin.cases (motive := fun _ => Representative X) a v) i)) =
      Fin.cases (ofRepresentative filter a) (fun i => ofRepresentative filter (v i)) := by
  funext i
  cases i using Fin.cases <;> rfl

/-- The witness condition in Łoś's theorem. In a choiceless inner model
it requires constructible representative graphs on the measured sets. -/
def ExistentialWitnesses (U : V) : Prop :=
  ∀ {n : Nat} (φ : Formula (n + 1)) (v : Fin n → Representative X),
    Large U (fun t => ∃ a : Point, φ.eval C (Fin.cases a (fun i => (v i).value t))) →
      ∃ g : Representative X, Large U (fun t => φ.eval C (Fin.cases (g.value t) (fun i => (v i).value t)))

omit [Point↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
theorem ExistentialWitnesses.of_selection {U : V}
    (select : ∀ (n : Nat) (φ : Formula (n + 1)) (v : Fin n → Representative X),
      Large U (fun t => ∃ a : Point, φ.eval C (Fin.cases a (fun i => (v i).value t))) →
        ∃ g : Representative X, Large U (fun t => φ.eval C (Fin.cases (g.value t) (fun i => (v i).value t)))) :
    ExistentialWitnesses (X := X) U :=
  fun {n} => select n

/-- Łoś's theorem for the quotient of the precise constructible graphs
used by the target ultrapower presentation. -/
theorem los {U : V} (filter : UltrafilterOn X U) (witnesses : ExistentialWitnesses (X := X) U)
    {n : Nat} (φ : Formula n) (v : Fin n → Representative X) :
    φ.eval (fun x y : Ultrapower U filter => x ∈ y) (fun i => ofRepresentative filter (v i)) ↔
      Large U (fun t => φ.eval C (fun i => (v i).value t)) := by
  induction φ with
  | mem i j => exact quotient_member filter (v i) (v j)
  | eq i j => exact quotient_equal filter (v i) (v j)
  | bot => exact ⟨False.elim, not_large_false filter⟩
  | imp p q hp hq =>
    simp only [Formula.eval, hp v, hq v]
    exact (large_imply filter _ _ (pointwise_definable p v)).symm
  | ex p hp =>
    simp only [Formula.eval]
    constructor
    · rintro ⟨a, sat⟩
      obtain ⟨graph, rfl⟩ := Quotient.exists_rep a
      have selected : p.eval (fun x y : Ultrapower U filter => x ∈ y)
          (Fin.cases (ofRepresentative filter graph) (fun i => ofRepresentative filter (v i))) := sat
      have read := (hp (Fin.cases graph v)).mp (by
        rw [quotients_cons filter graph v]
        exact selected)
      exact large_mono read fun t ht => ⟨graph.value t, by simpa only [values_cons] using ht⟩
    · intro available
      obtain ⟨g, gives⟩ := witnesses p v available
      have read := (hp (Fin.cases g v)).mpr (by simpa only [values_cons] using gives)
      exact ⟨ofRepresentative filter g, by simpa only [quotients_cons] using read⟩

/-- The constant graphs give the elementary map entering the
ultrapower, before any identification with a transitive collapse. -/
theorem los_constants {U : V} (filter : UltrafilterOn X U) (witnesses : ExistentialWitnesses (X := X) U)
    {n : Nat} (φ : Formula n) (v : Fin n → Point) :
    φ.eval (fun x y : Ultrapower U filter => x ∈ y) (fun i => ofRepresentative filter (Representative.constant (v i))) ↔
      φ.eval C v := by
  rw [los filter witnesses φ (fun i => Representative.constant (v i))]
  have agrees (t : Point) (inside : t.val ∈ X) : (fun i => (Representative.constant (v i)).value t) = v :=
    funext fun i => Representative.constant_value (v i) t inside
  constructor
  · rintro ⟨A, inU, valid⟩
    obtain ⟨sub, known, present⟩ := filter.2.1 A inU
    obtain ⟨t, member⟩ := (ne_empty_iff_isNonempty.mp present).nonempty
    let pt : Point := ⟨t, class_mem known member⟩
    have satisfied := valid pt member
    change φ.eval C (fun i => (Representative.constant (v i)).value pt) at satisfied
    rwa [agrees pt (sub t member)] at satisfied
  · intro result
    refine ⟨X, filter.1, fun t inside => ?_⟩
    change φ.eval C (fun i => (Representative.constant (v i)).value t)
    rwa [agrees t inside]

/-- The ultrapower and the constructible class satisfy the same closed
sentences once the constructible witness selection is available. -/
theorem ultrapower_sentence_iff {U : V} (filter : UltrafilterOn X U) (witnesses : ExistentialWitnesses (X := X) U)
    (σ : SetTheorySentence) : (Ultrapower U filter)↓[ℒₛₑₜ] ⊧ σ ↔ Point↓[ℒₛₑₜ] ⊧ σ := by
  have transfer := los_constants filter witnesses (OpenTuring.FirstOrder.MembershipFragment.lower σ id Empty.elim) (![] : Fin 0 → Point)
  have empty : (fun i : Fin 0 => ofRepresentative filter (Representative.constant ((![] : Fin 0 → Point) i))) = ![] :=
    Subsingleton.elim _ _
  rw [empty] at transfer
  exact (OpenTuring.FirstOrder.MembershipFragment.closed_eval σ).symm.trans (transfer.trans (OpenTuring.FirstOrder.MembershipFragment.closed_eval σ))

theorem ultrapower_models_zf {U : V} (filter : UltrafilterOn X U)
    (witnesses : ExistentialWitnesses (X := X) U) : (Ultrapower U filter)↓[ℒₛₑₜ] ⊧* 𝗭𝗙 :=
  models_theory_iff.mpr fun σ hσ => (ultrapower_sentence_iff filter witnesses σ).mpr (Theory.models Point 𝗭𝗙 hσ)

end OpenTuring.Theory.I0.Iteration
