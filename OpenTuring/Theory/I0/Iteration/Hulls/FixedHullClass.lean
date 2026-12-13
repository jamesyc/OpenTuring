module
public import OpenTuring.SetTheory.Classes.TransitiveClassStages
public import OpenTuring.Theory.I0.Iteration.Ultrapower.ClassMap
public import OpenTuring.Theory.I0.Iteration.Hulls.FixedHullFormula

public section

open OpenTuring.SetTheory.Classes (RelativeConstructible base_in_class class_mem relativeConstructibleStage relativeConstructibleStage_defines relativeConstructible_defines stages_subset)

open OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Classes (TransitiveClass)
open OpenTuring.SetTheory.Classes (ConstructiblePoint basePoint class_set_stage class_zf)

namespace OpenTuring.Theory.I0.Iteration

open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory

open OpenTuring.SetTheory.Classes (relativeConstructibleDef relativeConstructibleStageDef)
open OpenTuring.SetTheory.RelativeHierarchy

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

@[expose] def CommonFixedPoint (X history p : V) : Prop :=
  RelativeConstructible X p ∧ FixedByIteration X history p

def commonFixedPointDef : SetTheorySemisentence 3 :=
  “X history p. !relativeConstructibleDef X p ∧ !fixedByIterationDef X history p”

theorem commonFixedPoint_defines : ℒₛₑₜ-relation₃[V] CommonFixedPoint via commonFixedPointDef :=
  .mk fun v => by simp [commonFixedPointDef, CommonFixedPoint, relativeConstructible_defines.iff, fixedByIteration_defines.iff,
    Matrix.comp_vecCons', Function.comp_def, Matrix.vec_single_eq_const]

/-- The union of the hulls obtained at common fixed stages from the
carrier and a fixed parameter. A fixed finite ordinal tuple can be
used as the single parameter. -/
@[expose] def FixedHullMember (X history x : V) : Prop :=
  ∃ a p, CommonFixedOrdinal X history a ∧ CommonFixedPoint X history p ∧
    x ∈ definableHull (insert p (insert X X)) (relativeConstructibleStage X a)

def fixedHullMemberDef : SetTheorySemisentence 3 :=
  “X history x. ∃ a p stage base params H, !commonFixedOrdinalDef X history a ∧ !commonFixedPointDef X history p ∧
    !relativeConstructibleStageDef stage X a ∧ !insert.dfn base X X ∧ !insert.dfn params p base ∧
    !definableHullDef H params stage ∧ x ∈ H”

theorem fixedHullMember_defines : ℒₛₑₜ-relation₃[V] FixedHullMember via fixedHullMemberDef :=
  .mk fun v => by simp [fixedHullMemberDef, FixedHullMember, commonFixedOrdinal_defines.iff, commonFixedPoint_defines.iff,
    relativeConstructibleStage_defines.iff, insert.defined.iff, definableHull_defines.iff,
    Matrix.comp_vecCons', Function.comp_def, Matrix.vec_single_eq_const]

theorem FixedHullMember.constructible {X history x : V} (member : FixedHullMember X history x) :
    RelativeConstructible X x := by
  obtain ⟨a, p, ordered, _, hit⟩ := member
  exact ⟨a, ordered.1, (mem_definableHull.mp hit).1⟩

theorem fixed_hull_support_val {X : V} [(ConstructiblePoint X)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    (carrier support : ConstructiblePoint X) :
    (insert support (insert carrier carrier) : ConstructiblePoint X).val =
      insert support.val (insert carrier.val carrier.val) :=
  (TransitiveClass.insert_val support (insert carrier carrier)).trans
    (congrArg (insert support.val) (TransitiveClass.insert_val carrier carrier))

/-- Each fixed parameter and all carrier elements lie in a common fixed hull. -/
theorem Witness.fixed_hull_contains_parameters {height κ W X U graph history square p : V}
    (w : Witness height κ W X U graph) (closed : OpenTuring.SetTheory.Rank.SuccClosed w.heightOrdinal.toOrdinal)
    (clock : CarrierRangeClock X) (pairs : square ∈ (X ×ˢ X) ^ X) (onto : range square = X ×ˢ X)
    (states : ∀ n ∈ (ω : V), IterationState height W X (znth history n)) (fixed : CommonFixedPoint X history p) :
    ∀ x ∈ insert p (insert X X), FixedHullMember X history x := by
  let D := insert p (insert X X)
  have constructible (x : V) (hx : x ∈ D) : RelativeConstructible X x := by
    rcases mem_insert.mp hx with same | hx
    · exact same.symm ▸ fixed.1
    · rcases mem_insert.mp hx with same | hx
      · exact same.symm ▸ base_in_class X
      · exact class_mem (base_in_class X) hx
  obtain ⟨α, covers⟩ := class_set_stage constructible
  obtain ⟨β, beyond, indexFixed⟩ := w.common_fixed_ordinals_of_clock closed clock states α
  have includes : D ⊆ relativeConstructibleStage X β.val := subset_trans covers (stages_subset X (le_of_lt beyond))
  exact fun x hx => ⟨β.val, p, ⟨β.ordinal, indexFixed⟩, fixed, subset_definableHull includes x hx⟩

theorem Witness.fixed_hull_contains_base {height κ W X U graph history square : V}
    (w : Witness height κ W X U graph) (closed : OpenTuring.SetTheory.Rank.SuccClosed w.heightOrdinal.toOrdinal)
    (clock : CarrierRangeClock X) (pairs : square ∈ (X ×ˢ X) ^ X) (onto : range square = X ×ˢ X)
    (states : ∀ n ∈ (ω : V), IterationState height W X (znth history n)) :
    ∀ a ∈ insert X X, FixedHullMember X history a := by
  have fixedC : CommonFixedPoint X history X := ⟨base_in_class X, fun n hn => by
    obtain ⟨_, state⟩ := (states n hn).2
    exact state.fixesCarrier⟩
  exact fun a ha => w.fixed_hull_contains_parameters closed clock pairs onto states fixedC a (mem_insert.mpr (.inr ha))

/-- The actual finite maps preserve the union of the fixed hulls. -/
theorem Witness.maps_fixed_hull_class {height κ W X graph history n x y : V}
    (state : Witness height κ W X (kpair.π₁ (znth history n)) graph) (time : n ∈ (ω : V))
    (member : FixedHullMember X history x) (edge : MapAt X (kpair.π₁ (znth history n)) x y) :
    FixedHullMember X history y := by
  letI := class_zf X
  let Point := ConstructiblePoint X
  let C := basePoint X
  obtain ⟨a, p, indexFixed, fixed, hit⟩ := member
  let α := indexFixed.1.toOrdinal
  let index : Point := ⟨a, OpenTuring.SetTheory.Classes.ordinal_in_class X α⟩
  let support : Point := ⟨p, fixed.1⟩
  let S := relativeConstructibleStage C index
  let D := insert support (insert C C)
  let H := definableHull D S
  have carrierTransitive : IsTransitive X := state.carrier.symm ▸ OpenTuring.SetTheory.Rank.level_transitive state.heightOrdinal.toOrdinal.succ
  have readS : S.val = relativeConstructibleStage X a := TransitiveClass.stage_val_at_ambient_ordinal C carrierTransitive (OpenTuring.SetTheory.Classes.ordinal_in_class X) α
  have readD : D.val = insert p (insert X X) := fixed_hull_support_val C support
  have readH : H.val = definableHull (insert p (insert X X)) (relativeConstructibleStage X a) := by
    change (definableHull D S).val = _
    rw [definableHull_val, readS, readD]
  have xIn : x ∈ H.val := readH.symm ▸ hit
  have fixesIndex : state.classMap index = index := Subtype.ext (state.classMap_value index a (indexFixed.2 n time))
  have fixesSupport : state.classMap support = support := Subtype.ext (state.classMap_value support p (fixed.2 n time))
  have fixesS : state.classMap S = S := fixes_constructible_stage state.classMap_elementary state.classMap_carrier fixesIndex
  have fixesH : state.classMap H = H := state.classMap_fixes_definable_hull fixesS fixesSupport
  have mapH : MapAt X (kpair.π₁ (znth history n)) H.val H.val := by simpa only [fixesH] using state.classMap_at H
  have yIn := (state.map_mem_iff (class_mem H.property xIn) H.property edge mapH).mp xIn
  exact ⟨a, p, indexFixed, fixed, readH ▸ yIn⟩

end OpenTuring.Theory.I0.Iteration
