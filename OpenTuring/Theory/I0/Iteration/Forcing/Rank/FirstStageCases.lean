module
public import OpenTuring.Theory.I0.Iteration.Choice.ChoiceForcingRankShortChoice
public import OpenTuring.Theory.I0.Iteration.Forcing.Rank.WitnessGround

public section

open OpenTuring.SetTheory.Classes (RelativeConstructible base_in_class)

open OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Classes (TransitiveClass)
open OpenTuring.FirstOrder
open scoped OpenTuring.FirstOrder.DirectTranslation
open OpenTuring.SetTheory.Classes (ConstructiblePoint class_zf)

namespace OpenTuring.SetTheory.Forcing
open OpenTuring.Theory.I0.Iteration
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory

open OpenTuring.SetTheory.Rank (cumulativeLevel)
open OpenTuring.SetTheory.RankStage OpenTuring.SetTheory.RelativeHierarchy OpenTuring.Theory.I0.Iteration RankGround RankForcing OpenTuring.SetTheory.OrdinalChoice
attribute [local instance] OpenTuring.Theory.I0.Iteration.stageSetStructure
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] [Countable V]

private def rankPointsEquiv {P : V → Prop} [TransitiveClass P] [Nonempty (Subtype P)]
    [(Subtype P)↓[ℒₛₑₜ] ⊧* 𝗭𝗙] (h : Ordinal (Subtype P)) (γ : Ordinal V)
    (same : (cumulativeLevel h.val).val = cumulativeLevel γ.val) : Points h ≃ Points γ where
  toFun p := ⟨p.val.val,same ▸ p.property⟩
  invFun p :=
    let inside : p.val ∈ (cumulativeLevel h.val).val := same.symm ▸ p.property
    ⟨⟨p.val,TransitiveClass.mem (cumulativeLevel h.val).property inside⟩,inside⟩
  left_inv _ := rfl
  right_inv _ := rfl

omit [Countable V] in
private theorem levels_injective (a b : Ordinal V) (eq : cumulativeLevel a.val = cumulativeLevel b.val) : a = b := by
  rcases lt_trichotomy a b with low | same | high
  · exact (mem_irrefl _ ((congrArg (fun T : V => T ∈ cumulativeLevel b.val) eq).mp
      (OpenTuring.SetTheory.Rank.level_in_level b low))).elim
  · exact same
  · exact (mem_irrefl _ ((congrArg (fun T : V => T ∈ cumulativeLevel a.val) eq.symm).mp
      (OpenTuring.SetTheory.Rank.level_in_level a high))).elim

private theorem history_choice_on_rank_of_equiv {B S : Type}
    [SetStructure B] [Nonempty B] [B↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    [SetStructure S] [Nonempty S] [S↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    (γB : Ordinal B) (closedB : OpenTuring.SetTheory.Rank.SuccClosed γB)
    (E : S ≃ Points γB) (edges : ∀ x y : S, x ∈ y ↔ E x ∈ E y)
    (fail : ¬ ∃ θ : Ordinal S, ¬ HistoryChoice θ.val) :
    ∀ α δ : Ordinal B, α < γB → δ < γB → HistoryChoiceOn α.val (℘ (cumulativeLevel δ.val)) := by
  letI : Nonempty (Points γB) := ⟨E (Classical.choice inferInstance)⟩
  letI : (Points γB)↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := zf_of_membership_equiv E edges
  let P (x : B) := x ∈ cumulativeLevel γB.val
  letI : TransitiveClass P := ⟨fun {_ _} hx hy => (OpenTuring.SetTheory.Rank.level_transitive γB).transitive _ hx _ hy,by unfold P; definability⟩
  letI : Nonempty (Subtype P) := inferInstanceAs (Nonempty (Points γB))
  letI : (Subtype P)↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := inferInstanceAs ((Points γB)↓[ℒₛₑₜ] ⊧* 𝗭𝗙)
  intro α δ ha hd
  let a : Points γB := ⟨α.val,OpenTuring.SetTheory.Rank.ordinal_subset_level γB _ ha⟩
  let ia := ((TransitiveClass.ordinal_iff (P := P) a).mpr α.ordinal).toOrdinal
  let x := E.symm a
  have xOrd : IsOrdinal x := by
    have eq : E ∘ ![x] = ![a] := by funext i; exact Fin.cases (E.apply_symm_apply a) (fun j => j.elim0) i
    have test := OpenTuring.FirstOrder.MembershipFragment.equiv_realize E edges IsOrdinal.dfn ![x]
    rw [eq] at test
    exact (IsOrdinal.defined.iff ![x]).mp (test.mpr ((IsOrdinal.defined.iff ![a]).mpr ia.ordinal))
  have old : HistoryChoice x := Classical.byContradiction (fun no => fail ⟨xOrd.toOrdinal,no⟩)
  have choice : HistoryChoice a := E.apply_symm_apply a ▸ (history_choice_equiv E edges x).mp old
  exact rank_history_choice_on γB closedB ia
    ⟨_,RankGround.power_small γB closedB ⟨_,OpenTuring.SetTheory.Rank.level_in_level γB hd⟩⟩ choice


omit [Countable V] in
private theorem history_choice_on_rank_of_level_values {P Q : V → Prop}
    [TransitiveClass P] [TransitiveClass Q]
    [Nonempty (Subtype P)] [(Subtype P)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    [Nonempty (Subtype Q)] [(Subtype Q)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    (h : Ordinal (Subtype P)) (γB : Ordinal (Subtype Q)) (γ : Ordinal V)
    (levelsA : (cumulativeLevel h.val).val = cumulativeLevel γ.val)
    (levelsB : (cumulativeLevel γB.val).val = cumulativeLevel γ.val)
    [Nonempty (Points h)] [(Points h)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    (closedB : OpenTuring.SetTheory.Rank.SuccClosed γB) (fail : ¬ ∃ θ : Ordinal (Points h), ¬ HistoryChoice θ.val) :
    ∀ α δ : Ordinal (Subtype Q), α < γB → δ < γB →
      HistoryChoiceOn α.val (℘ (cumulativeLevel δ.val)) := by
  let E := (rankPointsEquiv h γ levelsA).trans (rankPointsEquiv γB γ levelsB).symm
  have edges (x y : Points h) : x ∈ y ↔ E x ∈ E y := Iff.rfl
  exact history_choice_on_rank_of_equiv γB closedB E edges fail

/-- The normalized rank either already supplies bounded carrier choice,
or has an ordinal failure for the verified initial-width construction. -/
theorem _root_.OpenTuring.Theory.I0.Iteration.Witness.first_stage_cases {height κ W X U graph s k : V}
    (w : Witness height κ W X U graph) (closed : OpenTuring.SetTheory.Rank.SuccClosed w.heightOrdinal.toOrdinal)
    (trace : InverseReflection.OrbitTrace height X U κ s)
    (d : DiagonalGround X k) :
    letI := class_zf X
    letI := class_zf (extensionBase X k)
    let A := ConstructiblePoint X
    let H : A := ⟨height,OpenTuring.SetTheory.Classes.ordinal_in_class X w.heightOrdinal.toOrdinal⟩
    let h := ((TransitiveClass.ordinal_iff H).mpr w.heightOrdinal).toOrdinal
    ∃ ne : Nonempty (Points h), letI := ne
    ∃ zf : (Points h)↓[ℒₛₑₜ] ⊧* 𝗭𝗙, letI := zf
      (∃ θ : Ordinal (Points h), ¬HistoryChoice θ.val) ∨
      ∃ (M : Type) (_ : Nonempty M) (structureM : SetStructure M), letI := structureM
        M↓[ℒₛₑₜ] ⊧* OpenTuring.Theory.I0.zfcI0 ∧ ∀ φ : ArithmeticSentence,
          (ExtendedPoint X k)↓[ℒₛₑₜ] ⊧ OpenTuring.OmegaInterpretation.arithmeticTranslation.translate φ ↔
          M↓[ℒₛₑₜ] ⊧ OpenTuring.OmegaInterpretation.arithmeticTranslation.translate φ := by
  letI := class_zf X
  letI := class_zf (extensionBase X k)
  let A := ConstructiblePoint X
  let B := ExtendedPoint X k
  let H : A := ⟨height,OpenTuring.SetTheory.Classes.ordinal_in_class X w.heightOrdinal.toOrdinal⟩
  let h := ((TransitiveClass.ordinal_iff H).mpr w.heightOrdinal).toOrdinal
  let γ := w.heightOrdinal.toOrdinal
  obtain ⟨_,_,orbit⟩ := InverseReflection.class_orbit_of_trace w trace
  have elem : OpenTuring.FirstOrder.MembershipFragment.Elementary (· ∈ ·) w.classMap := w.classMap_elementary
  let c := orbit.criticalOrdinal.toOrdinal
  have infinite : Ordinal.ω (V := A) < c := omega_below_critical elem c orbit.rises orbit.fixed
  letI : Nonempty (Points c) := rank_nonempty c infinite
  letI : Nonempty (Points h) := rank_nonempty h (infinite.trans orbit.below)
  letI : (Points h)↓[ℒₛₑₜ] ⊧* 𝗭𝗙 :=
    limit_rank_zf elem h c orbit.below orbit.fixed orbit.fixedHeight orbit.first orbit.shift orbit.stages orbit.cofinal orbit.rises
  refine ⟨inferInstance,inferInstance,?_⟩
  classical
  by_cases fail : ∃ θ : Ordinal (Points h), ¬HistoryChoice θ.val
  · exact .inl fail
  apply Or.inr
  obtain ⟨b,bLevel,target⟩ := d.target_if_rank_has_choice
  let C : B := ⟨X,extension_has_base X k⟩
  let γB : Ordinal B := ((TransitiveClass.ordinal_iff (⟨γ,OpenTuring.SetTheory.Classes.ordinal_in_class (extensionBase X k) γ⟩ : B)).mpr γ.ordinal).toOrdinal
  have presentA : RelativeConstructible X (cumulativeLevel γ.succ.val) := w.carrier ▸ base_in_class X
  have presentB : RelativeConstructible (extensionBase X k) (cumulativeLevel γ.succ.val) :=
    w.carrier ▸ extension_has_base X k
  have levelsA : (cumulativeLevel h.val).val = cumulativeLevel γ.val :=
    TransitiveClass.cumulativeLevel_val γ.succ presentA (OpenTuring.SetTheory.Classes.ordinal_in_class X) γ γ.lt_succ.le
  have levelsB : (cumulativeLevel γB.val).val = cumulativeLevel γ.val :=
    TransitiveClass.cumulativeLevel_val γ.succ presentB (OpenTuring.SetTheory.Classes.ordinal_in_class (extensionBase X k)) γ γ.lt_succ.le
  have next : γB.succ.val = (⟨γ.succ,OpenTuring.SetTheory.Classes.ordinal_in_class (extensionBase X k) γ.succ⟩ : B) :=
    Subtype.ext (TransitiveClass.succ_val γB.val)
  have rankB : cumulativeLevel γB.succ.val = C := by
    apply Subtype.ext
    rw [next]
    exact (TransitiveClass.cumulativeLevel_val γ.succ presentB (OpenTuring.SetTheory.Classes.ordinal_in_class (extensionBase X k)) γ.succ le_rfl).trans w.carrier.symm
  have same : b = γB := by
    have eq := levels_injective b.succ γB.succ (bLevel.trans rankB.symm)
    have succLe {x y : Ordinal B} (lt : x < y) : x.succ ≤ y := fun t ht => by
      rcases mem_succ_iff.mp ht with rfl | early
      · exact lt
      · exact y.ordinal.toIsTransitive.transitive _ lt _ early
    rcases lt_trichotomy b γB with low | same | high
    · exact (ne_of_lt (lt_of_le_of_lt (succLe low) γB.lt_succ) eq).elim
    · exact same
    · exact (ne_of_lt (lt_of_le_of_lt (succLe high) b.lt_succ) eq.symm).elim
  apply target
  rw [same]
  have closedB : OpenTuring.SetTheory.Rank.SuccClosed γB := by
    intro t ht
    have base := (TransitiveClass.ordinal_iff t.val).mp t.ordinal
    change (succ t.val).val ∈ γ.val
    rw [TransitiveClass.succ_val]
    exact closed base.toOrdinal ht
  exact history_choice_on_rank_of_level_values h γB γ levelsA levelsB closedB fail

end OpenTuring.SetTheory.Forcing
