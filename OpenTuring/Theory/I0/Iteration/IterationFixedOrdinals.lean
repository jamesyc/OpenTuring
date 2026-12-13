module
public import OpenTuring.Theory.I0.Iteration.Ultrapower.ClassMap
public import OpenTuring.Theory.I0.Iteration.FiniteIteration
public import OpenTuring.Theory.I0.Iteration.Rank.OrdinalClosure

public section

open OpenTuring.SetTheory.Classes (class_mem)

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Classes (TransitiveClass)
open OpenTuring.SetTheory.Classes (ConstructiblePoint class_zf)

namespace OpenTuring.Theory.I0.Iteration

open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Rank (cumulativeLevel_mono)
open OpenTuring.SetTheory.RelativeHierarchy
open OpenTuring.SetTheory.Choice (definable_ordinal_selector)

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- A clock long enough to bound all ranges indexed by the carrier.
Only the ordinal and the indicated ground functions are involved. -/
@[expose] def CarrierRangeClock (X : V) : Prop :=
  ∃ θ : Ordinal V, θ.val ≠ ∅ ∧ OpenTuring.SetTheory.Rank.SuccClosed θ ∧ ∀ f ∈ θ.val ^ X, ∃ a ∈ θ.val, range f ⊆ a

theorem range_clock_of_choice {X square a b : V} (choice : V↓[ℒₛₑₜ] ⊧ Axiom.choice)
    (ha : a ∈ X) (hb : b ∈ X) (ne : b ≠ a) (fn : square ∈ (X ×ˢ X) ^ X) (surj : range square = X ×ˢ X) :
    CarrierRangeClock X := by
  obtain ⟨θ,least,_⟩ := carrierTheta_exists_unique X
  obtain ⟨nz,limit⟩ := carrierTheta_succClosed least ha hb ne fn surj
  exact ⟨least.1.toOrdinal,nz,limit,fun _ f => carrierTheta_bounds_carrier_ranges least limit choice fn surj f⟩

/-- The finite class maps have cofinally many common fixed ordinals
that are also closed under a given monotone definable operation. -/
theorem Witness.iteration_fixed_ordinals_of_clock {height κ W X U graph history : V}
    (w : Witness height κ W X U graph) (closed : OpenTuring.SetTheory.Rank.SuccClosed w.heightOrdinal.toOrdinal)
    (largeClock : CarrierRangeClock X)
    (states : ∀ n ∈ (ω : V), IterationState height W X (znth history n))
    (extra : V → V) (extraDef : ℒₛₑₜ-function₁[V] extra) (extraOrdinal : ∀ a : Ordinal V, IsOrdinal (extra a.val))
    (extraMono : ∀ a b : Ordinal V, a ≤ b → extra a.val ⊆ extra b.val) (start : Ordinal V) :
    ∃ δ : Ordinal V, start < δ ∧
      (∀ n ∈ (ω : V), MapAt X (kpair.π₁ (znth history n)) δ.val δ.val) ∧ ∀ a ∈ δ.val, extra a ∈ δ.val := by
  letI := class_zf X
  let Point := ConstructiblePoint X
  let μ (n : V) := kpair.π₁ (znth history n)
  let Images (a n y : V) := MapAt X (μ n) a y
  have imagesDef (a : V) : ℒₛₑₜ-relation[V] (Images a) := by
    letI := mapAt_definable_with_measure X
    unfold Images μ
    definability
  let Bounds (a b : V) := ∀ n ∈ (ω : V), ∀ y, Images a n y → y ∈ b
  have boundsDef : ℒₛₑₜ-relation[V] Bounds := by
    letI := mapAt_definable_with_measure X
    unfold Bounds Images μ
    definability
  have candidate (a : Ordinal V) : ∃ b, IsOrdinal b ∧ Bounds a.val b := by
    let p : Point := ⟨a.val, OpenTuring.SetTheory.Classes.ordinal_in_class X a⟩
    have pointOrdinal : IsOrdinal p := (TransitiveClass.ordinal_iff p).mpr a.ordinal
    have total (n : V) (hn : n ∈ (ω : V)) : ∃! y, Images a.val n y := by
      obtain ⟨_, state⟩ := (states n hn).2
      exact ⟨(state.classMap p).val, state.classMap_at p, fun y edge => (state.classMap_value p y edge).symm⟩
    obtain ⟨ys, lists⟩ := replacement_rel_exists_of_mem_existsUnique (ω : V) (Images a.val) total (imagesDef a.val)
    have ordered (y : V) (hy : y ∈ ys) : IsOrdinal y := by
      obtain ⟨n, hn, edge⟩ := (lists y).mp hy
      obtain ⟨_, state⟩ := (states n hn).2
      have mapped : IsOrdinal (state.classMap p) :=
        (SetTheoryMap.relation state.classMap_elementary IsOrdinal.defined ![p]).mp pointOrdinal
      exact state.classMap_value p y edge ▸ (TransitiveClass.ordinal_iff (state.classMap p)).mp mapped
    let top := (IsOrdinal.sUnion ordered).toOrdinal
    refine ⟨top.succ.val, top.succ.ordinal, fun n hn y edge => ?_⟩
    have present := (lists y).mpr ⟨n, hn, edge⟩
    exact lt_of_le_of_lt (show (ordered y present).toOrdinal ≤ top from subset_sUnion_of_mem present) top.lt_succ
  obtain ⟨F, fDef, choiceSpec⟩ := definable_ordinal_selector Bounds boundsDef
  have least (a : Ordinal V) := (choiceSpec a.val).resolve_right (fun missing => missing.1 (candidate a))
  have monotone (a b : Ordinal V) (ab : a ≤ b) : F a.val ⊆ F b.val := by
    apply (least a).2.2 _ (least b).1
    intro n hn y ay
    obtain ⟨_, state⟩ := (states n hn).2
    let a' : Point := ⟨a.val, OpenTuring.SetTheory.Classes.ordinal_in_class X a⟩
    let b' : Point := ⟨b.val, OpenTuring.SetTheory.Classes.ordinal_in_class X b⟩
    have bound := (least b).2.1 n hn _ (state.classMap_at b')
    rcases eq_or_lt_of_le ab with same | before
    · exact (least b).2.1 n hn y ((congrArg Ordinal.val same) ▸ ay)
    · have below := (state.map_mem_iff a'.property b'.property ay (state.classMap_at b')).mp before
      exact (least b).1.toIsTransitive.transitive _ bound y below
  obtain ⟨θ,nonzero,θLimit,boundsClock⟩ := largeClock
  have positive : (⊥ : Ordinal V) < θ := lt_of_le_of_ne bot_le (fun eq => nonzero (congrArg Ordinal.val eq).symm)
  let G (a : V) := F a ∪ extra a
  have gDef : ℒₛₑₜ-function₁[V] G := by unfold G; definability
  have ordered (a : Ordinal V) : IsOrdinal (G a.val) := by
    unfold G
    rcases le_total (least a).1.toOrdinal (extraOrdinal a).toOrdinal with left | right
    · have included : F a.val ⊆ extra a.val := left
      rw [union_eq_iff_left.mpr included]
      exact extraOrdinal a
    · have included : extra a.val ⊆ F a.val := right
      rw [union_eq_iff_right.mpr included]
      exact (least a).1
  have growing (a b : Ordinal V) (ab : a ≤ b) : G a.val ⊆ G b.val := by
    intro x hx
    exact mem_union_iff.mpr ((mem_union_iff.mp hx).imp (monotone a b ab x) (extraMono a b ab x))
  obtain ⟨δ, large, closedUnder, clock, clockFn, increasing, cofinal⟩ :=
    ordinal_closure_clock θ start positive θLimit G gDef ordered growing
  let p : Point := ⟨δ.val, OpenTuring.SetTheory.Classes.ordinal_in_class X δ⟩
  have extraClosed (a : V) (ha : a ∈ δ.val) : extra a ∈ δ.val := by
    let α := (δ.ordinal.of_mem ha).toOrdinal
    have below : (extraOrdinal α).toOrdinal ≤ (ordered α).toOrdinal := fun z hz => mem_union_iff.mpr (.inr hz)
    exact lt_of_le_of_lt below (show (ordered α).toOrdinal < δ from closedUnder a ha)
  refine ⟨δ, large, ?_, extraClosed⟩
  intro n hn
  obtain ⟨_, state⟩ := (states n hn).2
  have stateClosed : OpenTuring.SetTheory.Rank.SuccClosed state.heightOrdinal.toOrdinal :=
    (show state.heightOrdinal.toOrdinal = w.heightOrdinal.toOrdinal from Ordinal.ext rfl).symm ▸ closed
  have stable (a : Point) (inside : a ∈ p) : state.classMap a ∈ p := by
    let α := (δ.ordinal.of_mem (show a.val ∈ δ.val from inside)).toOrdinal
    have inF : (state.classMap a).val ∈ F α.val := (least α).2.1 n hn _ (state.classMap_at a)
    exact δ.ordinal.toIsTransitive.transitive _ (closedUnder a.val inside) _ (mem_union_iff.mpr (.inl inF))
  have bounded (f : Representative X) : ∃ a ∈ p, range f.graph ∩ p ⊆ a := by
    obtain ⟨a, ha, cutoff⟩ := carrier_ranges_bounded_at_clock θ.ordinal nonzero boundsClock
      clockFn increasing cofinal f.total
    let q : Point := ⟨a, class_mem p.property ha⟩
    refine ⟨q, ha, (TransitiveClass.subset_iff _ q).mpr ?_⟩
    rw [TransitiveClass.inter_val, class_range_val]
    exact cutoff
  have fixed := state.fixes_ordinal_of_bounded_ranges stateClosed p ((TransitiveClass.ordinal_iff p).mpr δ.ordinal) stable bounded
  simpa only [fixed] using state.classMap_at p

/-- The finite class maps have cofinally many common fixed ordinals
that are also closed under a given monotone definable operation. -/
theorem Witness.carrier_clock_of_choice {height κ W X U graph square : V}
    (w : Witness height κ W X U graph) (choice : V↓[ℒₛₑₜ] ⊧ Axiom.choice)
    (pairs : square ∈ (X ×ˢ X) ^ X) (onto : range square = X ×ˢ X) : CarrierRangeClock X := by
  have numbers : (ω : V) ⊆ X := w.carrier.symm ▸
    subset_trans w.naturals_below_height (cumulativeLevel_mono (le_of_lt w.heightOrdinal.toOrdinal.lt_succ))
  exact range_clock_of_choice choice (numbers _ zero_mem_ω) (numbers _ (ofNat_mem_ω 1))
    SetTheory.one_ne_zero pairs onto

theorem Witness.common_fixed_ordinals_of_clock {height κ W X U graph history : V}
    (w : Witness height κ W X U graph) (closed : OpenTuring.SetTheory.Rank.SuccClosed w.heightOrdinal.toOrdinal)
    (clock : CarrierRangeClock X)
    (states : ∀ n ∈ (ω : V), IterationState height W X (znth history n)) (start : Ordinal V) :
    ∃ δ : Ordinal V, start < δ ∧ ∀ n ∈ (ω : V), MapAt X (kpair.π₁ (znth history n)) δ.val δ.val := by
  obtain ⟨δ, beyond, fixed, _⟩ := w.iteration_fixed_ordinals_of_clock closed clock states
    (fun _ => (∅ : V)) (by definability) (fun _ => (⊥ : Ordinal V).ordinal) (fun _ _ _ => subset_refl _) start
  exact ⟨δ, beyond, fixed⟩

end OpenTuring.Theory.I0.Iteration
