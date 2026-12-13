module
public import OpenTuring.Theory.I0.Iteration.Hulls.ChartWitnessSelection
public import OpenTuring.Theory.I0.Iteration.Hulls.FixedHullClosure

public section

open OpenTuring.SetTheory.Classes (base_in_class)

open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Classes (ConstructiblePoint basePoint class_zf)

namespace OpenTuring.Theory.I0.Iteration

open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.FirstOrder.MembershipFragment (Formula)
open OpenTuring.FirstOrder.MembershipFragment (lower lower_eval)
open OpenTuring.SetTheory.RelativeHierarchy

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- An existential assertion with parameters in the fixed hull class
has a witness there if it has a witness in the constructible class. -/
theorem Witness.fixed_hull_exists_witness {height κ W X U graph history square : V}
    (w : Witness height κ W X U graph) (closed : OpenTuring.SetTheory.Rank.SuccClosed w.heightOrdinal.toOrdinal)
    (clock : CarrierRangeClock X) (pairs : square ∈ (X ×ˢ X) ^ X) (onto : range square = X ×ˢ X)
    (states : ∀ n ∈ (ω : V), IterationState height W X (znth history n)) {k : Nat}
    (φ : Formula (k + 1)) (args : Fin k → ConstructiblePoint X) (given : ∀ i, FixedHullMember X history (args i).val)
    (available : ∃ y : ConstructiblePoint X, φ.eval ((· ∈ ·) : ConstructiblePoint X → ConstructiblePoint X → Prop) (Fin.cases y args)) :
    ∃ y : ConstructiblePoint X, FixedHullMember X history y.val ∧ φ.eval ((· ∈ ·) : ConstructiblePoint X → ConstructiblePoint X → Prop) (Fin.cases y args) := by
  letI := class_zf X
  let Point := ConstructiblePoint X
  let C := basePoint X
  obtain ⟨c, hc, y, describes, uniqueness⟩ := w.least_chart_witness_exists closed φ args available
  have fixedC : CommonFixedPoint X history X := ⟨base_in_class X, fun n hn => by
    obtain ⟨_, state⟩ := (states n hn).2
    exact state.fixesCarrier⟩
  have inHull := w.fixed_hull_contains_parameters closed clock pairs onto states fixedC
  let params : Fin (k + 2) → Point := C :> c :> args
  have paramsIn (i : Fin (k + 2)) : FixedHullMember X history (params i).val := by
    cases i using Fin.cases with
    | zero => exact inHull X (mem_insert.mpr (.inl rfl))
    | succ i =>
      cases i using Fin.cases with
      | zero => exact inHull c.val (mem_insert.mpr (.inr (mem_insert.mpr (.inr hc))))
      | succ i => exact given i
  let schema := leastChartWitnessDef φ
  let formula := lower schema id Empty.elim
  have identifies (z : Point) : formula.eval ((· ∈ ·) : ConstructiblePoint X → ConstructiblePoint X → Prop) (Fin.cases z params) ↔ z = y := by
    have assignments : (Fin.cases z params : Fin (k + 3) → Point) = z :> C :> c :> args := by
      funext i
      cases i using Fin.cases <;> rfl
    have selection : formula.eval ((· ∈ ·) : ConstructiblePoint X → ConstructiblePoint X → Prop) (Fin.cases z params) ↔ LeastChartWitness C c φ args z := by
      have exactRead : formula.eval ((· ∈ ·) : ConstructiblePoint X → ConstructiblePoint X → Prop) (Fin.cases z params) ↔ schema.Evalb (z :> C :> c :> args) := by
        rw [assignments]
        change (lower schema id Empty.elim).eval (fun a b : Point => a ∈ b) _ ↔ _
        simpa only [Function.comp_id, Empty.eq_elim, Semiformula.Evalb.eq_1] using
          lower_eval schema id Empty.elim (z :> C :> c :> args)
      exact exactRead.trans (leastChartWitness_eval φ C c z args)
    exact selection.trans ⟨uniqueness z, fun eq => eq.symm ▸ describes⟩
  have selected := w.fixed_hull_closed_under_formula closed clock pairs onto states formula y params paramsIn identifies
  exact ⟨y, selected, describes.satisfies⟩

abbrev FixedHullPoint (X history : V) := {x : ConstructiblePoint X // FixedHullMember X history x.val}

/-- The inclusion of the fixed-hull class into the constructible class is elementary. -/
theorem Witness.fixed_hull_elementary {height κ W X U graph history square : V}
    (w : Witness height κ W X U graph) (closed : OpenTuring.SetTheory.Rank.SuccClosed w.heightOrdinal.toOrdinal)
    (clock : CarrierRangeClock X) (pairs : square ∈ (X ×ˢ X) ^ X) (onto : range square = X ×ˢ X)
    (states : ∀ n ∈ (ω : V), IterationState height W X (znth history n)) {k : Nat} (φ : Formula k) :
    ∀ params : Fin k → FixedHullPoint X history,
      φ.eval (fun a b : FixedHullPoint X history => a.val.val ∈ b.val.val) params ↔
        φ.eval ((· ∈ ·) : ConstructiblePoint X → ConstructiblePoint X → Prop) (Subtype.val ∘ params) := by
  induction φ with
  | mem => exact fun _ => Iff.rfl
  | eq => exact fun _ => Subtype.ext_iff
  | bot => exact fun _ => Iff.rfl
  | imp p q hp hq => exact fun params => imp_congr (hp params) (hq params)
  | @ex k body ih =>
    intro params
    change (∃ y : FixedHullPoint X history, body.eval (fun a b : FixedHullPoint X history => a.val.val ∈ b.val.val)
      (Fin.cases y params)) ↔ ∃ y : ConstructiblePoint X, body.eval ((· ∈ ·) : ConstructiblePoint X → ConstructiblePoint X → Prop) (Fin.cases y (Subtype.val ∘ params))
    have assigns (y : FixedHullPoint X history) : Subtype.val ∘ Fin.cases y params =
        Fin.cases y.val (Subtype.val ∘ params) := by
      funext i
      cases i using Fin.cases <;> rfl
    constructor
    · rintro ⟨y, truth⟩
      refine ⟨y.val, ?_⟩
      rw [← assigns y]
      exact (ih (Fin.cases y params)).mp truth
    · intro found
      obtain ⟨y, belongs, truth⟩ := w.fixed_hull_exists_witness closed clock pairs onto states body (Subtype.val ∘ params)
        (fun i => (params i).property) found
      let v : FixedHullPoint X history := ⟨y,belongs⟩
      refine ⟨v, (ih (Fin.cases v params)).mpr ?_⟩
      rw [assigns v]
      exact truth

end OpenTuring.Theory.I0.Iteration
