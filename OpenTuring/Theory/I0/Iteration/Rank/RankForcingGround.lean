module
public import OpenTuring.SetTheory.Classes.Coded.Arithmetic
public import OpenTuring.Theory.I0.Iteration.Choice.ChoiceForcingGround
public import OpenTuring.Theory.I0.Iteration.Limit.LimitOrbitTransfer
public import OpenTuring.Theory.I0.Iteration.Consistency
public import OpenTuring.SetTheory.Omega.Constructible
public import OpenTuring.Theory.I0.Iteration.Forcing.Rank.CarrierClock

public section

open OpenTuring.SetTheory.Classes (RelativeConstructible base_in_class class_mem)

open OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory.Choice (OrdinalCover)

open OpenTuring.SetTheory OpenTuring.SetTheory.Choice
open OpenTuring.SetTheory.Classes (TransitiveClass)
open OpenTuring.FirstOrder
open scoped OpenTuring.FirstOrder.DirectTranslation
open OpenTuring.SetTheory.Graphs

open OpenTuring.SetTheory.Classes (ConstructiblePoint basePoint class_zf)

namespace OpenTuring.SetTheory.Forcing
open OpenTuring.Theory.I0.Iteration
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Coding.AssignmentCode (At)

open OpenTuring.SetTheory.Rank (cumulativeLevel cumulativeLevel_mono)
open OpenTuring.SetTheory.RelativeHierarchy OpenTuring.Theory.I0.Iteration OpenTuring.SetTheory.Graphs

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] [Countable V]

/-- The inner class with the adjoined diagonal carries the source rank
theory. Every subset of its carrier was already in the smaller
constructible class on which the diagonal is elementary. -/
structure DiagonalGround (Y k : V) : Prop where
  transitive : IsTransitive Y
  subsets : ∀ a ⊆ Y, RelativeConstructible (extensionBase Y k) a → RelativeConstructible Y a
  model : (ExtendedPoint Y k)↓[ℒₛₑₜ] ⊧* OpenTuring.SetTheory.Rank.rankChoiceTheory
  graph : letI := class_zf Y; k ∈ (℘ (basePoint Y)).val ^ (℘ (basePoint Y)).val
  presentation : letI := class_zf Y; CarrierPresentation (basePoint Y)
  choice : letI := class_zf Y; OpenTuring.SetTheory.Choice.PointedDC (ConstructiblePoint Y)
  embedding : letI := class_zf Y
    ∃ j : ConstructiblePoint Y → ConstructiblePoint Y, OpenTuring.FirstOrder.MembershipFragment.Elementary (· ∈ ·) j ∧
      (∀ x ∈ ℘ (basePoint Y), At (fun a b : V => a ∈ b) k x.val (j x).val) ∧
      ∃ h c v : ConstructiblePoint Y, ClassOrbit h c v j ∧ Seq v ∧ basePoint Y = cumulativeLevel (succ h)

/-- Normalize a proper witness in a countable ground with ordinal
covers and ordinary dependent choice. Adjoining its first-limit
diagonal gives a rank embedding without adding subsets of its carrier. -/
theorem normalize_in_generated_ground {height κ W X U graph C : V}
    (w : Witness height κ W X U graph) (closed : OpenTuring.SetTheory.Rank.SuccClosed w.heightOrdinal.toOrdinal)
    (criticalOrbit : letI := class_zf X
      ∃ v : ConstructiblePoint X, Seq v ∧ ClassOrbit
        (⟨height,OpenTuring.SetTheory.Classes.ordinal_in_class X w.heightOrdinal.toOrdinal⟩ : ConstructiblePoint X)
        (⟨κ,OpenTuring.SetTheory.Classes.ordinal_in_class X w.criticalOrdinal.toOrdinal⟩ : ConstructiblePoint X) v w.classMap)
    (dc : OpenTuring.SetTheory.Choice.PointedDC V) (pop : IsNonempty C)
    (covers : ∀ A : V, IsNonempty A → OrdinalCover C A) :
    ∃ Y k : V, DiagonalGround Y k := by
  letI := class_zf X
  let C₀ := basePoint X
  obtain ⟨q,fn,surj⟩ := RankStage.class_carrier_square C₀ w.heightOrdinal.toOrdinal closed w.naturals_below_height w.carrier
  have pairs : q.val ∈ (X ×ˢ X) ^ X := by
    simpa only [class_product_val,C₀,basePoint] using (class_function_iff q C₀ (C₀ ×ˢ C₀)).mp fn
  have onto : range q.val = X ×ˢ X := (class_range_val q).symm.trans ((congrArg Subtype.val surj).trans (class_product_val C₀ C₀))
  have numbers : (ω : V) ⊆ X := w.carrier.symm ▸
    subset_trans w.naturals_below_height (cumulativeLevel_mono (le_of_lt w.heightOrdinal.toOrdinal.lt_succ))
  have clock := range_clock_from_covers pop covers (numbers _ zero_mem_ω) (numbers _ (ofNat_mem_ω 1)) SetTheory.one_ne_zero pairs onto
  obtain ⟨s,_,_,start,each⟩ := w.iteration_history closed
  obtain ⟨Y,carrier,tr,ident⟩ := w.first_limit_is_constructible closed clock pairs onto each zero_mem_ω
  letI := class_zf Y
  let D := ℘ (basePoint Y)
  obtain ⟨k,graphFn,edges,rank⟩ := w.first_limit_rank_extension closed clock pairs onto each start carrier ident
  have agree (a : V) (sub : a ⊆ Y) (inside : RelativeConstructible (extensionBase Y k) a) :
      RelativeConstructible Y a :=
    (ident a).mp (w.no_new_diagonal_subsets closed clock pairs onto start each carrier
      ((ident Y).mpr (base_in_class Y)) ((ident D.val).mpr D.property) graphFn
      (fun x hx y => (OpenTuring.SetTheory.Coding.SetAssignments.at_iff_mem_kpair k x y).symm.trans (edges x hx y)) sub inside)
  obtain ⟨chart,pointed⟩ := ForwardConsistency.first_limit_choice w closed clock dc pairs onto each carrier ident
  letI := class_zf (extensionBase Y k)
  have members := ForwardConsistency.graph_members_constructible graphFn
  have model := ForwardConsistency.rank_model (extension_pointed_of_agreement tr members agree chart pointed) (rank agree)
  have classes : AmbientCollapsed X s = RelativeConstructible Y := funext fun z => propext (ident z)
  let obtainsMap (P : V → Prop) := ∃ j : Subtype P → Subtype P,
    OpenTuring.FirstOrder.MembershipFragment.Elementary (fun a b : Subtype P => a.val ∈ b.val) j ∧
    ∀ (x : Subtype P) (y : V), DiagonalAt X s x.val y ↔ y = (j x).val
  have map := w.diagonal_elementary closed clock pairs onto each
  obtain ⟨j,elem,acts⟩ := (classes ▸ (show obtainsMap (AmbientCollapsed X s) from map) : obtainsMap (RelativeConstructible Y))
  obtain ⟨v,sq,orbit⟩ := criticalOrbit
  exact ⟨Y,k,tr,agree,model,graphFn,chart,pointed,j,elem,(fun x hx => (edges x.val hx (j x).val).mpr ((acts x (j x).val).mpr rfl)),
    w.diagonal_has_orbit closed clock pairs onto start each ident carrier tr j acts v sq orbit⟩

/-- Starting from the actual rank-and-DC search theory, pass to an
ordinal-covered constructible class containing its given graph, then
normalize the proper witness there. Both class inclusions preserve
the source model's arithmetic, including its nonstandard integers. -/
theorem normalized_source (model : V↓[ℒₛₑₜ] ⊧* OpenTuring.SetTheory.Rank.rankChoiceTheory) :
    ∃ B : V, letI := class_zf B
      ∃ Y k : ConstructiblePoint B, DiagonalGround Y k ∧
        ∀ σ : ArithmeticSentence, letI := class_zf (extensionBase Y k)
          V↓[ℒₛₑₜ] ⊧ OpenTuring.OmegaInterpretation.arithmeticTranslation.translate σ ↔
          (ExtendedPoint Y k)↓[ℒₛₑₜ] ⊧ OpenTuring.OmegaInterpretation.arithmeticTranslation.translate σ := by
  have rank := model.models_set (show RankStatement.rankEmbeddingSentence ∈ OpenTuring.SetTheory.Rank.rankChoiceTheory from .inr (.inr rfl))
  have dc := OpenTuring.SetTheory.Choice.models_iff_pointed.mp (model.models_set
    (show OpenTuring.SetTheory.Choice.pointedSentence ∈ OpenTuring.SetTheory.Rank.rankChoiceTheory from .inr (.inl rfl)))
  obtain ⟨γ,code,coded,moved⟩ := RankStatement.models_iff_embedding.mp rank
  obtain ⟨δ,limit,naturals,_,inner⟩ := containing_rank_embedding γ coded moved
  let B := cumulativeLevel δ.succ.val
  letI := class_zf B
  let h : ConstructiblePoint B := ⟨γ,OpenTuring.SetTheory.Classes.ordinal_in_class B γ⟩
  let height := ((TransitiveClass.ordinal_iff h).mpr γ.ordinal).toOrdinal
  obtain ⟨g,gCode,changes⟩ := inner
  have localRank := (RankStatement.models_iff_embedding (V := ConstructiblePoint B)).mpr ⟨height,g,gCode,changes⟩
  have localDC := rank_constructible_pointed δ limit naturals (X := B) rfl dc
  have chart := rank_carrier_presentation δ limit naturals (X := B) rfl
  obtain ⟨level,closed,_,⟨e,elementary,nontrivial⟩,least⟩ := RankStatement.embedding_at_least_limit localRank
  obtain ⟨κ,below,moves,fixes⟩ := rank_graph_has_critical level closed elementary nontrivial
  obtain ⟨s,inside,orbit,sup,w,agrees⟩ := minimal_rank_iteration level κ closed elementary nontrivial least below moves fixes localDC
  let X := cumulativeLevel level.succ.val
  letI := class_zf X
  let v : ConstructiblePoint X := ⟨s,class_mem (base_in_class X) inside⟩
  let levelPoint : ConstructiblePoint X := ⟨level,OpenTuring.SetTheory.Classes.ordinal_in_class X level⟩
  have fn : v ∈ levelPoint ^ (ω : ConstructiblePoint X) := by
    apply (class_function_iff v _ levelPoint).mpr
    rw [(TransitiveClass.omega_val TransitiveClass.ContainsOmega.omega_mem)]
    exact orbit.indexed
  have seq : Seq v := ⟨IsFunction.of_mem fn,ω,domain_eq_of_mem_function fn,inferInstance⟩
  have structured := class_orbit_data level κ closed below (X := X) rfl elementary fixes orbit inside sup w.classMap_elementary agrees
  obtain ⟨Y,k,normalized⟩ := normalize_in_generated_ground w closed ⟨v,seq,structured⟩ localDC chart.populated chart.covers
  letI := class_zf (extensionBase Y k)
  have old := TransitiveClass.ContainsOmega.omega_mem (P := RelativeConstructible B)
  have new := TransitiveClass.ContainsOmega.omega_mem (P := RelativeConstructible (extensionBase Y k))
  exact ⟨B,Y,k,normalized,fun σ => (RelativeHierarchy.arithmetic_iff (X := B) σ).symm.trans
    (RelativeHierarchy.arithmetic_iff (X := extensionBase Y k) σ).symm⟩

end OpenTuring.SetTheory.Forcing
