module
public import OpenTuring.SetTheory.Classes.TransitiveClassStages
public import OpenTuring.Theory.I0.Iteration.Limit.LimitDescent
public import OpenTuring.Theory.I0.Iteration.Limit.TailCollapse

public section

open OpenTuring.SetTheory.Classes (RelativeConstructible class_mem relativeConstructibleStage stages_subset)

open OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Classes (TransitiveClass)
open OpenTuring.SetTheory.Classes (ConstructiblePoint basePoint class_set_stage class_zf)

namespace OpenTuring.Theory.I0.Iteration
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.RelativeHierarchy


variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Read the component map on a particular hull from the original
proper seed. All parameters used by this relation belong to L(X). -/
@[expose] def HullLimitValue (C seed a s t x y : V) : Prop :=
  InnerLimitValue C seed (⟨⟨a,s⟩ₖ,⟨t,x⟩ₖ⟩ₖ : V) y

def hullLimitValueDef : SetTheorySemisentence 7 :=
  “C seed a s t x y. ∃ l r code, !kpair.dfn l a s ∧ !kpair.dfn r t x ∧ !kpair.dfn code l r ∧ !innerLimitValueDef C seed code y”

theorem hullLimitValue_defines : Defined (fun v : Fin 7 → V => HullLimitValue (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)) hullLimitValueDef :=
  .mk fun v => by simp [hullLimitValueDef,HullLimitValue,kpair.defined.iff,innerLimitValue_defines.iff,
    Matrix.comp_vecCons',Function.comp_def,Matrix.vec_single_eq_const]

section Iteration
variable {height κ W X U graph history square : V}
variable (w : Witness height κ W X U graph) (closed : OpenTuring.SetTheory.Rank.SuccClosed w.heightOrdinal.toOrdinal)
variable (clock : CarrierRangeClock X) (pairs : square ∈ (X ×ˢ X) ^ X) (onto : range square = X ×ˢ X)
variable (start : znth history 0 = (⟨U,graph⟩ₖ : V))
variable (each : ∀ i ∈ (ω : V), IterationState height W X (znth history i) ∧ Advances X (znth history i) (znth history (SetTheory.succ i)))
include w closed clock pairs onto start each

theorem Witness.hull_limit_value_iff (a s t x y : ConstructiblePoint X) :
    letI := class_zf X
    let C := basePoint X
    IsOrdinal a → OrdinalSupport s → FixedByIteration X history a.val → FixedByIteration X history s.val →
    t ∈ (ω : ConstructiblePoint X) → x ∈ definableHull (insert s (insert C C)) (relativeConstructibleStage C a) →
    (HullLimitValue C (⟨graph,w.proper⟩ : ConstructiblePoint X) a s t x y ↔ LimitValueAt X history t.val x.val y.val) := by
  letI := class_zf X
  let Point := ConstructiblePoint X
  let seed : Point := ⟨graph,w.proper⟩
  let code : Point := ⟨⟨a,s⟩ₖ,⟨t,x⟩ₖ⟩ₖ
  dsimp only
  intro ord support fa fs ht hx
  have time := (TransitiveClass.omega_val (P := RelativeConstructible X) TransitiveClass.ContainsOmega.omega_mem) ▸ (show t.val ∈ (ω : Point).val from ht)
  obtain ⟨p,rep,unique⟩ := w.ambient_limit_map_at closed clock pairs onto (fun k hk => (each k hk).1) time x.property
  obtain ⟨trace,read,alive⟩ := w.trace_at_fixed_hull closed clock pairs onto start each a s t x ord support fa fs ht hx rep
  have corr := (traceCorresponds_iff seed code p).mpr ⟨trace,read,alive⟩
  apply (w.inner_value_iff closed clock pairs onto start each code y corr).trans
  exact ⟨fun h => ⟨p,rep,h⟩,fun ⟨q,hq,atQ⟩ => unique q hq ▸ atQ⟩

omit start in
/-- All carrier points fit into a single hull with support fixed at
every time of the iteration. -/
theorem Witness.fixed_carrier_hull :
    letI := class_zf X
    let C := basePoint X
    ∃ a s : ConstructiblePoint X, CommonFixedOrdinal X history a.val ∧ OrdinalSupport s ∧
      FixedByIteration X history s.val ∧ insert C C ⊆ definableHull (insert s (insert C C)) (relativeConstructibleStage C a) := by
  letI := class_zf X
  let Point := ConstructiblePoint X
  let C := basePoint X
  let states := fun k hk => (each k hk).1
  obtain ⟨_,s,_,seq,finite,ordinal,fs,_⟩ := w.fixed_ordinal_hulls_cover closed clock pairs onto states C
  let D := insert s (insert C C)
  have inClass (u : V) (hu : u ∈ D.val) := class_mem D.property hu
  obtain ⟨α, bound⟩ := class_set_stage inClass
  obtain ⟨β,lt,fa⟩ := w.common_fixed_ordinals_of_clock closed clock states α
  let a : Point := ⟨β,OpenTuring.SetTheory.Classes.ordinal_in_class X β⟩
  have tr : IsTransitive X := w.carrier.symm ▸ OpenTuring.SetTheory.Rank.level_transitive w.heightOrdinal.toOrdinal.succ
  have stage : (relativeConstructibleStage C a).val = relativeConstructibleStage X β.val :=
    TransitiveClass.stage_val_at_ambient_ordinal C tr (OpenTuring.SetTheory.Classes.ordinal_in_class X) β
  have sub : D ⊆ relativeConstructibleStage C a := by
    apply (TransitiveClass.subset_iff D _).mpr
    rw [stage]
    exact subset_trans bound (stages_subset X (le_of_lt lt))
  exact ⟨a,s,⟨β.ordinal,fa⟩,⟨seq,finite,ordinal⟩,fs,fun x hx =>
    subset_definableHull sub x (mem_insert.mpr (.inr hx))⟩

omit start in
theorem Witness.hull_limit_value_at_time {t : V} (ht : t ∈ (ω : V)) (a s x y : ConstructiblePoint X) :
    letI := class_zf X
    let C := basePoint X
    CommonFixedOrdinal X history a.val → OrdinalSupport s → FixedByIteration X history s.val →
    x ∈ definableHull (insert s (insert C C)) (relativeConstructibleStage C a) →
    (HullLimitValue C (⟨_,((each t ht).1.2.choose_spec).proper⟩ : ConstructiblePoint X) a s 0 x y ↔ LimitValueAt X history t x.val y.val) := by
  letI := class_zf X
  let Point := ConstructiblePoint X
  dsimp only
  intro fa support fs hx
  let j := (each t ht).1.2.choose_spec
  have jClosed : OpenTuring.SetTheory.Rank.SuccClosed j.heightOrdinal.toOrdinal :=
    (show w.heightOrdinal.toOrdinal = j.heightOrdinal.toOrdinal from Ordinal.ext rfl) ▸ closed
  let tail := finiteTail history t
  have begins : znth tail 0 = (⟨kpair.π₁ (znth history t),kpair.π₂ (znth history t)⟩ₖ : V) := by
    rw [finiteTail_at _ _ zero_mem_ω,OpenTuring.OmegaInterpretation.add_zero]
    exact (each t ht).1.1
  have stays {p : V} (h : FixedByIteration X history p) : FixedByIteration X tail p := by
    intro n hn
    rw [finiteTail_at _ _ hn]
    exact h _ (OpenTuring.OmegaInterpretation.add_mem_omega t n ht hn)
  have atZero := j.hull_limit_value_iff jClosed clock pairs onto begins (finiteTail_steps ht each) a s 0 x y
    ((TransitiveClass.ordinal_iff a).mpr fa.1) support (stays fa.2) (stays fs) zero_mem_ω hx
  have shift := w.finite_tail_limit_value (a := x.val) (x := y.val) closed clock pairs onto each ht zero_mem_ω
  have zero : (0 : Point).val = (0 : V) := TransitiveClass.ofNat_val 0
  rw [zero] at atZero
  exact atZero.trans (by simpa only [OpenTuring.OmegaInterpretation.add_zero] using shift)

omit start in
/-- At every finite time, the seed at that time reads the corresponding
component map on the carrier using one fixed index and support. -/
theorem Witness.uniform_carrier_limit_values :
    letI := class_zf X
    let Point := ConstructiblePoint X
    let C := basePoint X
    ∃ a s : Point, CommonFixedOrdinal X history a.val ∧ FixedByIteration X history s.val ∧
      ∀ (t : V) (ht : t ∈ (ω : V)), ∀ x ∈ insert C C, ∀ y : Point,
        HullLimitValue C (⟨_,((each t ht).1.2.choose_spec).proper⟩ : Point) a s 0 x y ↔ LimitValueAt X history t x.val y.val := by
  letI := class_zf X
  let Point := ConstructiblePoint X
  obtain ⟨a,s,fa,support,fs,covers⟩ := w.fixed_carrier_hull closed clock pairs onto each
  refine ⟨a,s,fa,fs,fun t ht x hx y => ?_⟩
  exact w.hull_limit_value_at_time closed clock pairs onto each ht a s x y fa support fs (covers x hx)

end Iteration
end OpenTuring.Theory.I0.Iteration
