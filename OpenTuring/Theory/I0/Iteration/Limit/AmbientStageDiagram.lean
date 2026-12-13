module
public import OpenTuring.SetTheory.Classes.TransitiveClassStages
public import OpenTuring.Theory.I0.Iteration.Ultrapower.ClassMap
public import OpenTuring.Theory.I0.Iteration.Limit.CarrierLimit
public import OpenTuring.Theory.I0.Iteration.IterationFixedOrdinals

public section

open OpenTuring.SetTheory.Classes (RelativeConstructible class_mem relativeConstructibleStage relativeConstructibleStage_defines stage_in_class stages_subset)

open OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Classes (TransitiveClass)
open OpenTuring.SetTheory.Classes (ConstructiblePoint basePoint class_set_stage class_zf)

namespace OpenTuring.Theory.I0.Iteration

open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory


open OpenTuring.SetTheory.Recursion (sequenceFromRelation)
open OpenTuring.SetTheory.Classes (relativeConstructibleStageDef)
open OpenTuring.SetTheory.RelativeHierarchy

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private theorem restriction_defines :
    Defined (fun v : Fin 5 → V => Restricts (v 0) (v 1) (v 2) (v 3) (v 4)) OpenTuring.Theory.I0.ultrapowerRestrictionDef := by
  refine .mk fun v => ?_
  have shape : (![v 0,v 1,v 2,v 3,v 4] : Fin 5 → V) = v := by
    funext i
    fin_cases i <;> rfl
  exact shape ▸ restriction_eval (v 0) (v 1) (v 2) (v 3) (v 4)

private theorem stageRestriction_definable (X S history : V) :
    ℒₛₑₜ-relation[V] (fun n g => Restricts X (kpair.π₁ (znth history n)) S S g) := by
  let fields : Fin 5 → (Fin 2 → V) → V :=
    ![fun _ => X, fun v => kpair.π₁ (znth history (v 0)), fun _ => S, fun _ => S, fun v => v 1]
  have each (i : Fin 5) : (ℒₛₑₜ).DefinableFunction (fields i) := by
    fin_cases i <;> simp only [fields] <;> definability
  exact (Definable.substitution (f := fields) (restriction_defines (V := V)).to_definable each).of_iff fun v => by
    change Restricts X (kpair.π₁ (znth history (v 0))) S S (v 1) ↔
      Restricts (fields 0 v) (fields 1 v) (fields 2 v) (fields 3 v) (fields 4 v)
    rw [show fields 0 v = X from rfl, show fields 1 v = kpair.π₁ (znth history (v 0)) from rfl,
      show fields 2 v = S from rfl, show fields 3 v = S from rfl, show fields 4 v = v 1 from rfl]

/-- In the ambient model, every constructible set fixed by the finite
iterates carries their exact set-sized diagram. -/
theorem ambient_stage_diagram {height W X history S : V}
    (states : ∀ n ∈ (ω : V), IterationState height W X (znth history n))
    (present : RelativeConstructible X S)
    (fixed : ∀ n ∈ (ω : V), MapAt X (kpair.π₁ (znth history n)) S S) :
    ∃ maps, CarrierSystem S maps ∧
      ∀ n ∈ (ω : V), Restricts X (kpair.π₁ (znth history n)) S S (znth maps n) := by
  let R (n g : V) := Restricts X (kpair.π₁ (znth history n)) S S g
  have defined : ℒₛₑₜ-relation[V] R := stageRestriction_definable X S history
  have total (n : V) (hn : n ∈ (ω : V)) : ∃! g, R n g := by
    obtain ⟨_, state⟩ := (states n hn).2
    obtain ⟨B, g, restriction⟩ := state.set_restriction (fun _ hx => class_mem present hx)
    have bounded : range g ⊆ S := by
      intro y hy
      obtain ⟨x, entry⟩ := mem_range_iff.mp hy
      have hx := (mem_of_mem_functions restriction.1 entry).1
      exact (state.map_mem_iff (class_mem present hx) present ((restriction.map_iff hx).mpr entry) (fixed n hn)).mp hx
    have diagram : R n g :=
      ⟨mem_function_of_mem_function_of_subset (mem_function_range_of_mem_function restriction.1) bounded, restriction.2⟩
    exact ⟨g, diagram, fun _ other => subset_antisymm (other.subset_of_domain diagram (subset_refl S))
      (diagram.subset_of_domain other (subset_refl S))⟩
  have inPool (n : V) (hn : n ∈ (ω : V)) : ∃! g, g ∈ S ^ S ∧ R n g := by
    obtain ⟨g, exactG, unique⟩ := total n hn
    exact ⟨g, ⟨exactG.1, exactG⟩, fun _ h => unique _ h.2⟩
  obtain ⟨maps, _, _, _, reads⟩ := sequenceFromRelation (IsOrdinal.ω (V := V)) defined inPool
  refine ⟨maps, ⟨fun n hn => (reads n hn).1, ?_⟩, reads⟩
  intro n hn a ha b hb
  obtain ⟨_, state⟩ := (states n hn).2
  let g := znth maps n
  letI := IsFunction.of_mem (reads n hn).1
  let x (z : V) (hz : z ∈ S) : ConstructiblePoint X := ⟨z, class_mem present hz⟩
  have actual (z : V) (hz : z ∈ S) : value g z = (state.classMap (x z hz)).val :=
    OpenTuring.SetTheory.Graphs.value_of_entry (((reads n hn).map_iff hz).mp (state.classMap_at (x z hz)))
  have eq := state.classMap_elementary (.eq 0 1 : OpenTuring.FirstOrder.MembershipFragment.Formula 2) (![x a ha,x b hb] : Fin 2 → ConstructiblePoint X)
  change x a ha = x b hb ↔ state.classMap (x a ha) = state.classMap (x b hb) at eq
  change (a = b ↔ value g a = value g b) ∧ (a ∈ b ↔ value g a ∈ value g b)
  rw [actual a ha, actual b hb]
  exact ⟨Subtype.ext_iff.symm.trans (eq.trans Subtype.ext_iff),
    state.map_mem_iff (x a ha).property (x b hb).property (state.classMap_at (x a ha)) (state.classMap_at (x b hb))⟩

/-- Comparison of two representatives is independent of the fixed
stage used to bound their trajectories. -/
theorem ambient_diagram_compare {X history S T maps larger p q : V} {R : V → V → Prop}
    (included : S ⊆ T)
    (small : ∀ n ∈ (ω : V), Restricts X (kpair.π₁ (znth history n)) S S (znth maps n))
    (large : ∀ n ∈ (ω : V), Restricts X (kpair.π₁ (znth history n)) T T (znth larger n))
    (hp : p ∈ CarrierPairs S) (hq : q ∈ CarrierPairs S) :
    CarrierCompare R S maps p q ↔ CarrierCompare R T larger p q := by
  have agrees (n : V) (hn : n ∈ (ω : V)) (a : V) (ha : a ∈ S) :
      value (znth maps n) a = value (znth larger n) a := by
    letI := IsFunction.of_mem (small n hn).1
    letI := IsFunction.of_mem (large n hn).1
    obtain ⟨_, _, smallEntry⟩ := exists_of_mem_function (small n hn).1 a ha
    have largeEntry := (small n hn).subset_of_domain (large n hn) included _ smallEntry
    exact (OpenTuring.SetTheory.Graphs.value_of_entry smallEntry).trans (OpenTuring.SetTheory.Graphs.value_of_entry largeEntry).symm
  have extend {n a f : V} (run : CarrierRun S maps n a f) : CarrierRun T larger n a f := by
    refine ⟨run.sequence, run.length, subset_trans run.inCarrier included, run.first, run.before, fun i hi step => ?_⟩
    rw [run.after i hi step, agrees i hi _ (run.value_mem hi)]
  constructor
  · rintro ⟨n, hn, pn, qn, f, g, fr, gr, step⟩
    exact ⟨n, hn, pn, qn, f, g, extend fr, extend gr, step⟩
  · rintro ⟨n, hn, pn, qn, f, g, fr, gr, step⟩
    obtain ⟨a, ar⟩ := carrierRun_exists (start := kpair.π₁ p) (value_in_pairs hp) (fun k hk => (small k hk).1)
    obtain ⟨b, br⟩ := carrierRun_exists (start := kpair.π₁ q) (value_in_pairs hq) (fun k hk => (small k hk).1)
    have sameA := fr.unique (extend ar)
    have sameB := gr.unique (extend br)
    rw [sameA, sameB] at step
    exact ⟨n, hn, pn, qn, a, b, ar, br, step⟩

/-- The exact ambient diagrams on constructible stages cover every
ordinal bound in the original model of Choice. -/
theorem Witness.ambient_stage_diagram_above {height κ W X U graph history square : V}
    (w : Witness height κ W X U graph) (closed : OpenTuring.SetTheory.Rank.SuccClosed w.heightOrdinal.toOrdinal)
    (clock : CarrierRangeClock X)
    (pairs : square ∈ (X ×ˢ X) ^ X) (onto : range square = X ×ˢ X)
    (states : ∀ n ∈ (ω : V), IterationState height W X (znth history n)) (α : Ordinal V) :
    ∃ β : Ordinal V, α < β ∧
      let S := relativeConstructibleStage X β.val
      ∃ maps, CarrierSystem S maps ∧
        (∀ n ∈ (ω : V), Restricts X (kpair.π₁ (znth history n)) S S (znth maps n)) ∧
        ∀ n ∈ (ω : V), MapAt X (kpair.π₁ (znth history n)) S S := by
  letI := class_zf X
  let C := basePoint X
  let γ := w.heightOrdinal.toOrdinal
  obtain ⟨β, beyond, fixed⟩ := w.common_fixed_ordinals_of_clock closed clock states α
  let index : ConstructiblePoint X := ⟨β.val, OpenTuring.SetTheory.Classes.ordinal_in_class X β⟩
  let stage := relativeConstructibleStage C index
  have transitive : IsTransitive C.val := by
    change IsTransitive X
    rw [w.carrier]
    exact OpenTuring.SetTheory.Rank.level_transitive γ.succ
  have actual : stage.val = relativeConstructibleStage X β.val :=
    TransitiveClass.stage_val_at_ambient_ordinal C transitive (OpenTuring.SetTheory.Classes.ordinal_in_class X) β
  have stagesFixed : ∀ n ∈ (ω : V), MapAt X (kpair.π₁ (znth history n))
      (relativeConstructibleStage X β.val) (relativeConstructibleStage X β.val) := by
    intro n hn
    obtain ⟨_, state⟩ := (states n hn).2
    have indexFixed : state.classMap index = index := Subtype.ext (state.classMap_value index index.val (fixed n hn))
    have stageFixed : state.classMap stage = stage :=
      fixes_constructible_stage state.classMap_elementary state.classMap_carrier indexFixed
    rw [← actual]
    simpa only [stageFixed] using state.classMap_at stage
  obtain ⟨maps, system, reads⟩ := ambient_stage_diagram states (stage_in_class X β) stagesFixed
  exact ⟨β, beyond, maps, system, reads, stagesFixed⟩

@[expose] def AmbientNode (X p : V) : Prop :=
  p = (⟨kpair.π₁ p, kpair.π₂ p⟩ₖ : V) ∧ kpair.π₁ p ∈ (ω : V) ∧ RelativeConstructible X (kpair.π₂ p)

/-- Any set of representatives is covered by one of the exact ambient
stage diagrams. -/
theorem Witness.ambient_stage_diagram_covers {height κ W X U graph history square A : V}
    (w : Witness height κ W X U graph) (closed : OpenTuring.SetTheory.Rank.SuccClosed w.heightOrdinal.toOrdinal)
    (clock : CarrierRangeClock X)
    (pairs : square ∈ (X ×ˢ X) ^ X) (onto : range square = X ×ˢ X)
    (states : ∀ n ∈ (ω : V), IterationState height W X (znth history n))
    (nodes : ∀ p ∈ A, AmbientNode X p) :
    ∃ β : Ordinal V,
      let S := relativeConstructibleStage X β.val
      A ⊆ CarrierPairs S ∧ ∃ maps, CarrierSystem S maps ∧
        (∀ n ∈ (ω : V), Restricts X (kpair.π₁ (znth history n)) S S (znth maps n)) ∧
        ∀ n ∈ (ω : V), MapAt X (kpair.π₁ (znth history n)) S S := by
  let read := (kpair.π₂ : V → V)
  let defined : ℒₛₑₜ-function₁[V] read := by unfold read; definability
  let values := repl read defined A
  have inClass (x : V) (hx : x ∈ values) : RelativeConstructible X x := by
    obtain ⟨p, hp, rfl⟩ := (repl_spec defined).mp hx
    exact (nodes p hp).2.2
  obtain ⟨α, inside⟩ := class_set_stage inClass
  obtain ⟨β, beyond, maps, system, reads, fixed⟩ := w.ambient_stage_diagram_above closed clock pairs onto states α
  refine ⟨β, ?_, maps, system, reads, fixed⟩
  intro p hp
  obtain ⟨shape, time, _⟩ := nodes p hp
  have hit := inside (read p) ((repl_spec defined).mpr ⟨p, hp, rfl⟩)
  exact mem_prod_iff.mpr ⟨_, time, _, stages_subset X (le_of_lt beyond) _ hit, shape⟩

/-- Ambient comparison of any two representatives in the iteration.
The set stage bounds the calculation of their trajectories. -/
@[expose] def AmbientCompare (R : V → V → Prop) (X history p q : V) : Prop :=
  ∃ a, IsOrdinal a ∧ ∃ maps,
    let S := relativeConstructibleStage X a
    (∀ n ∈ (ω : V), Restricts X (kpair.π₁ (znth history n)) S S (znth maps n)) ∧
      p ∈ CarrierPairs S ∧ q ∈ CarrierPairs S ∧ CarrierCompare R S maps p q

def ambientCompareDef (relation : SetTheorySemisentence 2) : SetTheorySemisentence 4 :=
  “X history p q. ∃ a S maps N pairs, !IsOrdinal.dfn a ∧ !relativeConstructibleStageDef S X a ∧ !isω N ∧
    !prod.dfn pairs N S ∧ (∀ n ∈ N, ∃ state U g, !znth.dfn state history n ∧ !kpair.π₁.dfn U state ∧
      !znth.dfn g maps n ∧ !OpenTuring.Theory.I0.ultrapowerRestrictionDef X U S S g) ∧
    p ∈ pairs ∧ q ∈ pairs ∧ !(carrierCompareDef relation) S maps p q”

theorem ambientCompare_defines {R : V → V → Prop} {relation : SetTheorySemisentence 2}
    (defined : ℒₛₑₜ-relation[V] R via relation) :
    ℒₛₑₜ-relation₄[V] (AmbientCompare R) via ambientCompareDef relation :=
  .mk fun v => by simp [ambientCompareDef, AmbientCompare, CarrierPairs, IsOrdinal.defined.iff,
    relativeConstructibleStage_defines.iff, ω.defined.iff, prod.defined.iff, znth.defined.iff,
    kpair.π₁.defined.iff, restriction_defines.iff, (carrierCompare_defines defined).iff,
    Matrix.comp_vecCons', Function.comp_def, Matrix.vec_single_eq_const]

theorem Witness.ambient_compare_iff_stage {height κ W X U graph history square maps p q : V}
    (w : Witness height κ W X U graph) (closed : OpenTuring.SetTheory.Rank.SuccClosed w.heightOrdinal.toOrdinal)
    (clock : CarrierRangeClock X)
    (pairs : square ∈ (X ×ˢ X) ^ X) (onto : range square = X ×ˢ X)
    (states : ∀ n ∈ (ω : V), IterationState height W X (znth history n))
    (β : Ordinal V) {R : V → V → Prop}
    (restrictions : ∀ n ∈ (ω : V), Restricts X (kpair.π₁ (znth history n))
      (relativeConstructibleStage X β.val) (relativeConstructibleStage X β.val) (znth maps n))
    (hp : p ∈ CarrierPairs (relativeConstructibleStage X β.val))
    (hq : q ∈ CarrierPairs (relativeConstructibleStage X β.val)) :
    AmbientCompare R X history p q ↔ CarrierCompare R (relativeConstructibleStage X β.val) maps p q := by
  constructor
  · rintro ⟨a, ordinal, other, otherRestrictions, inP, inQ, compares⟩
    let α := ordinal.toOrdinal
    obtain ⟨δ, beyond, larger, _, largeRestrictions, _⟩ :=
      w.ambient_stage_diagram_above closed clock pairs onto states (max α β)
    have earlier : α ≤ δ := le_trans (le_max_left _ _) (le_of_lt beyond)
    have later : β ≤ δ := le_trans (le_max_right _ _) (le_of_lt beyond)
    have first := ambient_diagram_compare (R := R) (stages_subset X earlier)
      otherRestrictions largeRestrictions inP inQ
    have second := ambient_diagram_compare (R := R) (stages_subset X later) restrictions largeRestrictions hp hq
    exact second.mpr (first.mp compares)
  · exact fun compares => ⟨β.val, β.ordinal, maps, restrictions, hp, hq, compares⟩

private theorem CarrierRun.fixed_stage_membership {height W X history S T maps n a f : V}
    (run : CarrierRun T maps n a f)
    (states : ∀ i ∈ (ω : V), IterationState height W X (znth history i))
    (present : RelativeConstructible X T) (inClass : RelativeConstructible X S)
    (fixed : ∀ i ∈ (ω : V), MapAt X (kpair.π₁ (znth history i)) S S)
    (reads : ∀ i ∈ (ω : V), Restricts X (kpair.π₁ (znth history i)) T T (znth maps i)) :
    ∀ i ∈ (ω : V), znth f i ∈ S ↔ a ∈ S := by
  let P (i : V) := znth f i ∈ S ↔ a ∈ S
  have defined : ℒₛₑₜ-predicate[V] P := by unfold P; definability
  apply naturalNumber_induction P defined
  · change znth f 0 ∈ S ↔ a ∈ S
    rw [run.first]
  · intro i hi prior
    change znth f (SetTheory.succ i) ∈ S ↔ a ∈ S
    by_cases begun : n ⊆ i
    · obtain ⟨_, state⟩ := (states i hi).2
      have point := run.value_mem hi
      obtain ⟨b, _, entry⟩ := exists_of_mem_function (reads i hi).1 (znth f i) point
      letI := IsFunction.of_mem (reads i hi).1
      have preserves := state.map_mem_iff (class_mem present point) inClass
        (((reads i hi).map_iff point).mpr entry) (fixed i hi)
      rw [run.after i hi begun, OpenTuring.SetTheory.Graphs.value_of_entry entry]
      exact preserves.symm.trans prior
    · rwa [run.before i hi begun]

/-- A representative equal to, or below, one in a fixed transitive
stage already belongs to that stage. This bounds whole equivalence
classes and all predecessors by a set in the ambient model. -/
theorem ambient_compare_stays_in_stage {height W X history S p q : V} {R : V → V → Prop}
    (states : ∀ n ∈ (ω : V), IterationState height W X (znth history n))
    (present : RelativeConstructible X S) (fixed : ∀ n ∈ (ω : V), MapAt X (kpair.π₁ (znth history n)) S S)
    (closed : ∀ x y : V, R x y → y ∈ S → x ∈ S)
    (hp : p ∈ CarrierPairs S) (related : AmbientCompare R X history q p) : q ∈ CarrierPairs S := by
  obtain ⟨α, ordinal, maps, reads, inQ, _, compares⟩ := related
  obtain ⟨n, hn, _, _, f, g, left, right, step⟩ := compares
  have ambient := stage_in_class X ordinal.toOrdinal
  have y := (right.fixed_stage_membership states ambient present fixed reads n hn).mpr (value_in_pairs hp)
  have x := (left.fixed_stage_membership states ambient present fixed reads n hn).mp (closed _ _ step y)
  obtain ⟨i, hi, b, _, rfl⟩ := mem_prod_iff.mp inQ
  exact mem_prod_iff.mpr ⟨i, hi, b, by simpa only [kpair.π₂_kpair] using x, rfl⟩

end OpenTuring.Theory.I0.Iteration
