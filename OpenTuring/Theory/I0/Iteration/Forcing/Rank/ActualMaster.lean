module
public import OpenTuring.Theory.I0.Iteration.Choice.ChoiceForcingOuterMaster
public import OpenTuring.Theory.I0.Iteration.Forcing.Rank.OuterPrefixReflection

public section

open OpenTuring.SetTheory.Classes (RelativeConstructible)

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory OpenTuring.SetTheory.Choice
open OpenTuring.SetTheory.Classes (TransitiveClass)
open OpenTuring.SetTheory.Graphs

open OpenTuring.SetTheory.Classes (ConstructiblePoint class_zf)

namespace OpenTuring.SetTheory.Forcing.Iteration
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Rank (cumulativeLevel)
open OpenTuring.Theory.I0.Iteration OpenTuring.SetTheory.RelativeHierarchy RankGround OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.OrdinalChoice InverseReflection
attribute [local instance] OpenTuring.Theory.I0.Iteration.stageSetStructure
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] [Countable V]

/-- A failure of choice in the rank ground gives the actual initial
width and the complete fixed schedule in L(X). The reflected prefix
choice supplies the master for its full inverse-limit forcing. -/
theorem _root_.OpenTuring.Theory.I0.Iteration.Witness.actual_master_of_rank_failure
    {height κ W X U graph s : V} (w : Witness height κ W X U graph)
    (closed : OpenTuring.SetTheory.Rank.SuccClosed w.heightOrdinal.toOrdinal) (dc : OpenTuring.SetTheory.Choice.PointedDC V)
    (trace : OrbitTrace height X U κ s) :
    letI := class_zf X
    let A := ConstructiblePoint X
    let H : A := ⟨height,OpenTuring.SetTheory.Classes.ordinal_in_class X w.heightOrdinal.toOrdinal⟩
    let h := ((TransitiveClass.ordinal_iff H).mpr w.heightOrdinal).toOrdinal
    let K : A := ⟨κ,OpenTuring.SetTheory.Classes.ordinal_in_class X w.criticalOrdinal.toOrdinal⟩
    ∀ [Nonempty (Points h)] [(Points h)↓[ℒₛₑₜ] ⊧* 𝗭𝗙],
      (∃ θ : Ordinal (Points h), ¬HistoryChoice θ.val) →
      ∃ seed : Ordinal (Points h), (ω : Points h) ⊆ seed.val ∧ Ordinal.ω < seed ∧
        RegularLength seed.val ∧ ¬HistoryChoice seed.val ∧ (∀ t ∈ seed.val, HistoryChoice t) ∧
        seed.val.val ∈ cumulativeLevel K ∧
        ∃ schedule ∈ cumulativeLevel h.val ^ h.val,
          (∀ (i : A) (hi : i ∈ h.val),
            value schedule i = (scheduleRow seed.val ⟨i,OpenTuring.SetTheory.Rank.ordinal_subset_level h i hi⟩).val) ∧
          w.classMap schedule = schedule ∧
          ∃ table : History (finalCuts schedule) (priorWidths schedule) (priorCutoffs schedule) h.val,
            table.graph = posets schedule ∧ (∀ k ∈ h.val,
              let P := limitPoset (posets table.graph) (finalCuts schedule) k
              let R := limitOrder (posets table.graph) (orders table.graph) (finalCuts schedule) k
              let width := value (priorWidths schedule) k
              IsOrdinal width ∧ (∅ : A) ∈ width ∧
                ForcesRegular P R (topThread k) width ∧ ForcesShort P R (topThread k) width) ∧
            let P := limitPoset (posets table.graph) (finalCuts schedule) h.val
            let R := limitOrder (posets table.graph) (orders table.graph) (finalCuts schedule) h.val
            w.classMap P = P ∧ w.classMap R = R ∧ ∃ p ∈ P,
              ∀ G : GroundGeneric P (Refines R), G.holds p → ∀ q, G.holds q → G.holds (w.classMap q) := by
  letI := class_zf X
  let A := ConstructiblePoint X
  let H : A := ⟨height,OpenTuring.SetTheory.Classes.ordinal_in_class X w.heightOrdinal.toOrdinal⟩
  let h := ((TransitiveClass.ordinal_iff H).mpr w.heightOrdinal).toOrdinal
  dsimp only
  intro _ _ fails
  have hclosed : OpenTuring.SetTheory.Rank.SuccClosed h := by
    intro i ih
    change (SetTheory.succ i.val).val ∈ height
    rw [TransitiveClass.succ_val]
    exact closed ((TransitiveClass.ordinal_iff i.val).mp i.ordinal).toOrdinal ih
  obtain ⟨seq,_,orbit⟩ := class_orbit_of_trace w trace
  have elem : OpenTuring.FirstOrder.MembershipFragment.Elementary (· ∈ ·) w.classMap := w.classMap_elementary
  have hω : (ω : A) ∈ h.val := by
    have small := omega_below_critical elem orbit.criticalOrdinal.toOrdinal orbit.rises orbit.fixed
    exact h.ordinal.toIsTransitive.transitive _ orbit.below _ small
  have ambientNat : (ω : V) ⊆ cumulativeLevel height := by
    have small : (ω : V) ∈ height := (TransitiveClass.omega_val (P := RelativeConstructible X) TransitiveClass.ContainsOmega.omega_mem) ▸ (show (ω : A).val ∈ height from hω)
    exact subset_trans (w.heightOrdinal.toIsTransitive.transitive _ small) (OpenTuring.SetTheory.Rank.ordinal_subset_level w.heightOrdinal.toOrdinal)
  have oldDC : OpenTuring.SetTheory.Choice.PointedDC A :=
    rank_constructible_pointed w.heightOrdinal.toOrdinal closed ambientNat w.carrier dc
  have rankDC := rank_dc h (OpenTuring.SetTheory.Rank.ordinal_subset_level h (ω : A) hω) oldDC
  have historyDef : ℒₛₑₜ-predicate[Points h] HistoryChoice via OrdinalChoice.formula := by
    refine .mk fun v => ?_
    have eq : v = ![v 0] := by funext i; exact Fin.cases rfl (fun z => z.elim0) i
    exact (Iff.of_eq (congrArg (fun q => OrdinalChoice.formula.Evalb q) eq)).trans (OrdinalChoice.formula_eval (v 0))
  obtain ⟨seed,bad,least⟩ := exists_minimal (fun a : Points h => ¬HistoryChoice a)
    historyDef.to_definable.not fails
  have short (k : Ordinal (Points h)) (hk : k < seed) : HistoryChoice k.val :=
    Classical.byContradiction (fun notChoice => not_lt_of_ge (least k notChoice) hk)
  have ωseed : Ordinal.ω < seed :=
    lt_of_not_ge (fun le => bad ((InverseReflection.omega_history_choice rankDC).mono le))
  have nat : (ω : Points h) ⊆ seed.val := ωseed.le
  have regular := least_failure_regular seed bad short
  have shortAt (i : Points h) (hi : i ∈ seed.val) : HistoryChoice i :=
    short (seed.ordinal.of_mem hi).toOrdinal hi
  have seedSmall := initial_width_below_critical h elem orbit seed bad short
  obtain ⟨schedule,_,fn,read,fixed⟩ := outer_schedule h hclosed seed.val
  have fixedTable := fixed w.classMap elem orbit.fixedHeight (orbit.fixed _ seedSmall)
  obtain ⟨table,graphEq,rows⟩ := w.outer_history_forces_short closed dc trace seed nat regular shortAt seedSmall fn read
  let P (i : A) := limitPoset (posets (posets schedule)) (finalCuts schedule) i
  let R (i : A) := limitOrder (posets (posets schedule)) (orders (posets schedule)) (finalCuts schedule) i
  have shortAll (i : Ordinal A) (hi : i < h) : ForcesShort (P i.val) (R i.val) (topThread i.val)
      (value (priorWidths schedule) i.val) := by
    have out := (rows i.val hi).2.2.2
    rw [graphEq] at out
    exact out
  have outcome := outer_master_from_prefix_choice h elem orbit seq hclosed seed nat regular shortAt seedSmall fn read fixedTable
    (by
      intro i hi
      dsimp only
      intro law G
      exact (forcesShort_iff law.2.1 law.1 law.2.2.1 law.2.2.2 _).mp (shortAll i hi) G)
  refine ⟨seed,nat,ωseed,regular,bad,shortAt,seedSmall,schedule,fn,read,fixedTable,table,graphEq,rows,?_⟩
  rw [graphEq]
  exact outcome

end OpenTuring.SetTheory.Forcing.Iteration
