module
public import OpenTuring.Theory.I0.Iteration.Limit.AmbientStageDiagram
public import OpenTuring.Theory.I0.Iteration.Limit.CarrierLimitTail

public section

open OpenTuring.SetTheory.Classes (RelativeConstructible class_mem relativeConstructibleStage relativeConstructible_defines stage_in_class)

open OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory
namespace OpenTuring.Theory.I0.Iteration

open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory

open OpenTuring.SetTheory.Classes (relativeConstructibleDef)
open OpenTuring.SetTheory.RelativeHierarchy

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

local notation "E" => (fun (x y : V) => x ∈ y)

def ambientNodeDef : SetTheorySemisentence 2 :=
  “X p. ∃ n x N, !isω N ∧ !kpair.π₁.dfn n p ∧ !kpair.π₂.dfn x p ∧ !kpair.dfn p n x ∧ n ∈ N ∧ !relativeConstructibleDef X x”

theorem ambientNode_defines : ℒₛₑₜ-relation[V] AmbientNode via ambientNodeDef :=
  .mk fun v => by simp [ambientNodeDef, AmbientNode, ω.defined.iff, kpair.π₁.defined.iff,
    kpair.π₂.defined.iff, kpair.defined.iff, relativeConstructible_defines.iff,
    Matrix.comp_vecCons', Function.comp_def, Matrix.vec_single_eq_const]

theorem ambient_node_of_bounded {X S p : V} (present : RelativeConstructible X S) (hp : p ∈ CarrierPairs S) :
    AmbientNode X p := by
  obtain ⟨n, hn, x, hx, rfl⟩ := mem_prod_iff.mp hp
  simpa only [AmbientNode, kpair.π₁_kpair, kpair.π₂_kpair, eq_self, true_and] using And.intro hn (class_mem present hx)

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
private theorem eq_defines : ℒₛₑₜ-relation[V] (Eq : V → V → Prop) via “x y. x = y” :=
  .mk fun v => by simp

theorem ambient_agrees_symm {X history p q : V} (same : AmbientCompare Eq X history p q) :
    AmbientCompare Eq X history q p := by
  obtain ⟨a, ordinal, maps, reads, hp, hq, compares⟩ := same
  exact ⟨a, ordinal, maps, reads, hq, hp, agrees_symm compares⟩

theorem AmbientCompare.nodes {R : V → V → Prop} {X history p q : V} (compares : AmbientCompare R X history p q) :
    AmbientNode X p ∧ AmbientNode X q := by
  obtain ⟨a, ordinal, maps, _, hp, hq, _⟩ := compares
  have present := stage_in_class X ordinal.toOrdinal
  exact ⟨ambient_node_of_bounded present hp, ambient_node_of_bounded present hq⟩

/-- The full limit uses the earliest representative of each class. -/
@[expose] def AmbientLimitNode (X history p : V) : Prop :=
  AmbientNode X p ∧ ¬ ∃ q, AmbientNode X q ∧ kpair.π₁ q ∈ kpair.π₁ p ∧ AmbientCompare Eq X history p q

private def ambientAgreesDef : SetTheorySemisentence 4 := ambientCompareDef (“x y. x = y”)

private def earlierTimeDef : SetTheorySemisentence 2 :=
  “q p. ∃ i j, !kpair.π₁.dfn i q ∧ !kpair.π₁.dfn j p ∧ i ∈ j”

private theorem earlierTime_defines :
    Defined (fun v : Fin 2 → V => kpair.π₁ (v 0) ∈ kpair.π₁ (v 1)) earlierTimeDef :=
  .mk fun v => by simp [earlierTimeDef, kpair.π₁.defined.iff,
    Matrix.comp_vecCons', Function.comp_def, Matrix.vec_single_eq_const]

def ambientLimitNodeDef : SetTheorySemisentence 3 :=
  “X history p. !ambientNodeDef X p ∧ ¬∃ q,
    !ambientNodeDef X q ∧ !earlierTimeDef q p ∧ !ambientAgreesDef X history p q”

theorem ambientLimitNode_defines : ℒₛₑₜ-relation₃[V] AmbientLimitNode via ambientLimitNodeDef := by
  have equal : ℒₛₑₜ-relation₄[V] (AmbientCompare Eq) via ambientAgreesDef := ambientCompare_defines eq_defines
  exact .mk fun v => by
    simp [ambientLimitNodeDef, AmbientLimitNode, ambientNode_defines.iff, equal.iff, earlierTime_defines.iff,
      Matrix.comp_vecCons', Function.comp_def, Matrix.vec_single_eq_const]
    intro _
    constructor
    · intro h q node earlier
      rcases h q with absent | late | distinct
      · exact (absent node).elim
      · exact (late earlier).elim
      · exact distinct
    · intro h q
      by_cases node : AmbientNode (v 0) q
      · by_cases earlier : kpair.π₁ q ∈ kpair.π₁ (v 2)
        · exact .inr (.inr (h q node earlier))
        · exact .inr (.inl earlier)
      · exact .inl node

@[expose] def AmbientLimitAt (X history p q : V) : Prop :=
  AmbientLimitNode X history q ∧ AmbientCompare Eq X history p q

def ambientLimitAtDef : SetTheorySemisentence 4 :=
  “X history p q. !ambientLimitNodeDef X history q ∧ !ambientAgreesDef X history p q”

theorem ambientLimitAt_defines : ℒₛₑₜ-relation₄[V] AmbientLimitAt via ambientLimitAtDef := by
  have equal : ℒₛₑₜ-relation₄[V] (AmbientCompare Eq) via ambientAgreesDef := ambientCompare_defines eq_defines
  exact .mk fun v => by simp [ambientLimitAtDef, AmbientLimitAt, ambientLimitNode_defines.iff, equal.iff,
    Matrix.comp_vecCons', Function.comp_def, Matrix.vec_single_eq_const]

section Iteration

variable {height κ W X U graph history square : V}
variable (w : Witness height κ W X U graph) (closed : OpenTuring.SetTheory.Rank.SuccClosed w.heightOrdinal.toOrdinal)
variable (clock : CarrierRangeClock X) (pairs : square ∈ (X ×ˢ X) ^ X) (onto : range square = X ×ˢ X)
variable (states : ∀ n ∈ (ω : V), IterationState height W X (znth history n))

include w closed clock pairs onto states

theorem Witness.ambient_agrees_trans {p q r : V} (first : AmbientCompare Eq X history p q)
    (second : AmbientCompare Eq X history q r) : AmbientCompare Eq X history p r := by
  obtain ⟨β, bound, maps, system, reads, fixed⟩ := w.ambient_stage_diagram_covers closed clock pairs onto states
    (A := ({q} : V)) (fun z hz => (mem_singleton_iff.mp hz).symm ▸ first.nodes.2)
  have qIn := bound q (mem_singleton_iff.mpr rfl)
  have present := stage_in_class X β
  have pIn := ambient_compare_stays_in_stage (R := Eq) states present fixed (fun _ _ eq into => eq.symm ▸ into) qIn first
  have rIn := ambient_compare_stays_in_stage (R := Eq) states present fixed (fun _ _ eq into => eq.symm ▸ into) qIn
    (ambient_agrees_symm second)
  have atStage {a b : V} (ha : a ∈ CarrierPairs (relativeConstructibleStage X β.val))
      (hb : b ∈ CarrierPairs (relativeConstructibleStage X β.val)) :
      AmbientCompare Eq X history a b ↔ CarrierCompare Eq (relativeConstructibleStage X β.val) maps a b :=
    w.ambient_compare_iff_stage closed clock pairs onto states β reads ha hb
  exact (atStage pIn rIn).mpr (system.agrees_trans ((atStage pIn qIn).mp first) ((atStage qIn rIn).mp second))

theorem Witness.ambient_membership_respects_agreement {p p' q q' : V}
    (left : AmbientCompare Eq X history p p') (right : AmbientCompare Eq X history q q') :
    AmbientCompare E X history p q ↔ AmbientCompare E X history p' q' := by
  have nodes (r : V) (hr : r ∈ ({p,q} : V)) : AmbientNode X r := by
    rcases mem_insert.mp hr with rfl | inTail
    · exact left.nodes.1
    · exact (mem_singleton_iff.mp inTail).symm ▸ right.nodes.1
  obtain ⟨β, bound, maps, system, reads, fixed⟩ := w.ambient_stage_diagram_covers closed clock pairs onto states nodes
  have pIn := bound p (mem_insert.mpr (.inl rfl))
  have qIn := bound q (mem_insert.mpr (.inr (mem_singleton_iff.mpr rfl)))
  have present := stage_in_class X β
  have pIn' := ambient_compare_stays_in_stage (R := Eq) states present fixed (fun _ _ eq into => eq.symm ▸ into) pIn
    (ambient_agrees_symm left)
  have qIn' := ambient_compare_stays_in_stage (R := Eq) states present fixed (fun _ _ eq into => eq.symm ▸ into) qIn
    (ambient_agrees_symm right)
  have sameP := (w.ambient_compare_iff_stage closed clock pairs onto states β (R := Eq) reads pIn pIn').mp left
  have sameQ := (w.ambient_compare_iff_stage closed clock pairs onto states β (R := Eq) reads qIn qIn').mp right
  have sameLeft := system.compare_congr_left (R := E) (by definability)
    (fun n hn x hx y hy => (system.compares n hn x hx y hy).2) pIn pIn' qIn sameP
  have sameRight := system.mem_congr_right pIn' qIn qIn' sameQ
  have old := w.ambient_compare_iff_stage closed clock pairs onto states β (R := E) reads pIn qIn
  have new := w.ambient_compare_iff_stage closed clock pairs onto states β (R := E) reads pIn' qIn'
  exact old.trans (sameLeft.trans (sameRight.trans new.symm))

theorem Witness.ambient_limit_node_iff_bounded (β : Ordinal V) {maps p : V}
    (reads : ∀ n ∈ (ω : V), Restricts X (kpair.π₁ (znth history n))
      (relativeConstructibleStage X β.val) (relativeConstructibleStage X β.val) (znth maps n))
    (fixed : ∀ n ∈ (ω : V), MapAt X (kpair.π₁ (znth history n))
      (relativeConstructibleStage X β.val) (relativeConstructibleStage X β.val))
    (hp : p ∈ CarrierPairs (relativeConstructibleStage X β.val)) :
    AmbientLimitNode X history p ↔ p ∈ carrierLimitNodes (relativeConstructibleStage X β.val) maps := by
  let S := relativeConstructibleStage X β.val
  have present : RelativeConstructible X S := stage_in_class X β
  rw [mem_carrierLimitNodes]
  constructor
  · intro h
    refine ⟨hp, ?_⟩
    rintro ⟨q, hq, earlier, together⟩
    exact h.2 ⟨q, ambient_node_of_bounded present hq, earlier,
      (w.ambient_compare_iff_stage closed clock pairs onto states β reads hp hq).mpr together⟩
  · intro h
    refine ⟨ambient_node_of_bounded present hp, ?_⟩
    rintro ⟨q, _, earlier, together⟩
    have hq := ambient_compare_stays_in_stage (R := Eq) states present fixed (fun _ _ eq into => eq.symm ▸ into) hp
      (ambient_agrees_symm together)
    exact h.2 ⟨q, hq, earlier, (w.ambient_compare_iff_stage closed clock pairs onto states β reads hp hq).mp together⟩

theorem Witness.ambient_limit_representative {p : V} (hp : AmbientNode X p) :
    ∃ q, AmbientLimitNode X history q ∧ AmbientCompare Eq X history p q := by
  obtain ⟨β, bound, maps, system, reads, fixed⟩ := w.ambient_stage_diagram_covers closed clock pairs onto states
    (A := ({p} : V)) (fun z hz => (mem_singleton_iff.mp hz).symm ▸ hp)
  have pIn := bound p (mem_singleton_iff.mpr rfl)
  obtain ⟨q, hq, same⟩ := system.representative pIn
  have qIn := carrierLimitNodes_subset _ _ q hq
  exact ⟨q, (w.ambient_limit_node_iff_bounded closed clock pairs onto states β reads fixed qIn).mpr hq,
    (w.ambient_compare_iff_stage closed clock pairs onto states β reads pIn qIn).mpr same⟩

theorem Witness.ambient_limit_equal_nodes {p q : V} (hp : AmbientLimitNode X history p) (hq : AmbientLimitNode X history q)
    (equal : AmbientCompare Eq X history p q) : p = q := by
  obtain ⟨β, bound, maps, system, reads, fixed⟩ := w.ambient_stage_diagram_covers closed clock pairs onto states
    (A := ({p} : V)) (fun z hz => (mem_singleton_iff.mp hz).symm ▸ hp.1)
  have pIn := bound p (mem_singleton_iff.mpr rfl)
  have qIn := ambient_compare_stays_in_stage (R := Eq) states (stage_in_class X β) fixed
    (fun _ _ eq into => eq.symm ▸ into) pIn (ambient_agrees_symm equal)
  exact system.same_representative
    ((w.ambient_limit_node_iff_bounded closed clock pairs onto states β reads fixed pIn).mp hp)
    ((w.ambient_limit_node_iff_bounded closed clock pairs onto states β reads fixed qIn).mp hq)
    ((w.ambient_compare_iff_stage closed clock pairs onto states β reads pIn qIn).mp equal)

theorem Witness.ambient_limit_at_unique {p : V} (hp : AmbientNode X p) : ∃! q, AmbientLimitAt X history p q := by
  obtain ⟨q, node, agrees⟩ := w.ambient_limit_representative closed clock pairs onto states hp
  refine ⟨q, ⟨node, agrees⟩, fun r other => ?_⟩
  exact w.ambient_limit_equal_nodes closed clock pairs onto states other.1 node
    (w.ambient_agrees_trans closed clock pairs onto states (ambient_agrees_symm other.2) agrees)

end Iteration
end OpenTuring.Theory.I0.Iteration
