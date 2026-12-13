module
public import OpenTuring.Theory.I0.Iteration.Rank.HeightSplit
public import OpenTuring.Theory.I0.Iteration.Choice.ChoiceForcingConstructible
public import OpenTuring.Theory.I0.Iteration.Choice.ChoiceForcingExtension
public import OpenTuring.Theory.I0.Iteration.Limit.TailCollapseRankLimit
public import OpenTuring.SetTheory.Rank.FoundationRankChoice
public import OpenTuring.SetTheory.Choice.FromChoice
public import OpenTuring.Theory.I0.ZFC
public import OpenTuring.SetTheory.Coding.CodedElementarity
public import OpenTuring.SetTheory.Rank.FoundationCollection
public import OpenTuring.SetTheory.Coding.FoundationOperations
public import OpenTuring.SetTheory.Classes.RelativeConstructibleSemantics

@[expose] public section

open OpenTuring.SetTheory.Classes (RelativeConstructible class_mem)

open OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory OpenTuring.SetTheory.Choice
open OpenTuring.SetTheory.Classes (ConstructiblePoint basePoint class_zf)

namespace OpenTuring.Theory.I0.Iteration.ForwardConsistency
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.RelativeHierarchy OpenTuring.Theory.I0.Iteration OpenTuring.SetTheory.Choice OpenTuring.FirstOrder.MembershipFragment
open OpenTuring.FirstOrder.MembershipFragment (Formula)
open OpenTuring.SetTheory.Coding.AssignmentCode (At)


variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem rank_model (dc : PointedDC V)
    (rank : V↓[ℒₛₑₜ] ⊧ RankStatement.rankEmbeddingSentence) : V↓[ℒₛₑₜ] ⊧* OpenTuring.SetTheory.Rank.rankChoiceTheory := by
  constructor
  rintro σ (zf | pointed | moves)
  · exact Theory.models V 𝗭𝗙 zf
  · change σ = pointedSentence at pointed
    subst σ
    exact models_iff_pointed.mpr dc
  · change σ = RankStatement.rankEmbeddingSentence at moves
    subst σ
    exact rank

omit [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
private theorem consistent_from_model (model : V↓[ℒₛₑₜ] ⊧* OpenTuring.SetTheory.Rank.rankChoiceTheory) : Consistent OpenTuring.SetTheory.Rank.rankChoiceTheory := by
  apply consistent_iff_unprovable_bot.mpr
  intro proof
  simpa [models_iff] using models_of_provable model proof

theorem graph_members_constructible {Y k : V}
    (fn : letI := class_zf Y; k ∈ (℘ (basePoint Y)).val ^ (℘ (basePoint Y)).val) :
    ∀ p ∈ k, RelativeConstructible Y p := by
  let := class_zf Y
  let D := ℘ (basePoint Y)
  intro p hp
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_prod_iff.mp (subset_prod_of_mem_function fn p hp)
  let u : ConstructiblePoint Y := ⟨a,class_mem D.property ha⟩
  let v : ConstructiblePoint Y := ⟨b,class_mem D.property hb⟩
  exact (class_kpair_val u v) ▸ (⟨u,v⟩ₖ : ConstructiblePoint Y).property

private theorem lower_reads {M : Type} [SetStructure M] {n : Nat} (φ : SetTheorySemisentence n) (v : Fin n → M) :
    (lower φ id Empty.elim).eval (· ∈ ·) v ↔ φ.Evalb v := by
  simpa only [Semiformula.Evalb.eq_1, Function.comp_id, Empty.eq_elim] using
    lower_eval (V := M) φ id Empty.elim v

/-- The first-limit map preserves both the carrier presentation and DC.
These are first-order assertions, even when the limit carrier has a
different cumulative rank in the ambient universe. -/
theorem first_limit_choice {height κ W X U graph history square Y : V}
    (w : Witness height κ W X U graph) (closed : OpenTuring.SetTheory.Rank.SuccClosed w.heightOrdinal.toOrdinal)
    (clock : CarrierRangeClock X) (ambientDC : PointedDC V) (pairs : square ∈ (X ×ˢ X) ^ X) (onto : range square = X ×ˢ X)
    (each : ∀ i ∈ (ω : V), IterationState height W X (znth history i) ∧ Advances X (znth history i) (znth history (SetTheory.succ i)))
    (carrier : LimitValueAt X history 0 X Y)
    (ident : ∀ x, AmbientCollapsed X history x ↔ RelativeConstructible Y x) :
    let := class_zf Y
    CarrierPresentation (basePoint Y) ∧ PointedDC (ConstructiblePoint Y) := by
  let := class_zf X
  let := class_zf Y
  let C := basePoint X
  let D := basePoint Y
  let maps (P : V → Prop) := ∃ f : ConstructiblePoint X → Subtype P,
    (∀ a x, LimitValueAt X history 0 a.val x ↔ x = (f a).val) ∧
    ∀ {n : Nat} (φ : Formula n) (v : Fin n → ConstructiblePoint X), φ.eval ((· ∈ ·) : ConstructiblePoint X → ConstructiblePoint X → Prop) v ↔
      φ.eval (fun a b : Subtype P => a.val ∈ b.val) (f ∘ v)
  have before : maps (AmbientCollapsed X history) := w.first_limit_elementary closed clock pairs onto each zero_mem_ω
  have classes : AmbientCollapsed X history = RelativeConstructible Y := funext fun x => propext (ident x)
  obtain ⟨f,read,elem⟩ := (classes ▸ before : maps (RelativeConstructible Y))
  have image : f C = D := Subtype.ext ((read C Y).mp carrier).symm
  have preserves {n : Nat} (φ : SetTheorySemisentence n) (v : Fin n → ConstructiblePoint X) :
      φ.Evalb v ↔ φ.Evalb (f ∘ v) :=
    (lower_reads φ v).symm.trans ((elem (lower φ id Empty.elim) v).trans (lower_reads φ _))
  have chart := rank_carrier_presentation w.heightOrdinal.toOrdinal closed w.naturals_below_height w.carrier
  have chartAt := (preserves carrierPresentationDef ![C]).mp ((carrierPresentation_defines.iff ![C]).mpr chart)
  have mapped : f ∘ (![C] : Fin 1 → ConstructiblePoint X) = ![D] := by
    funext i
    exact Fin.cases image (fun q => q.elim0) i
  rw [mapped] at chartAt
  have oldDC := rank_constructible_pointed w.heightOrdinal.toOrdinal closed w.naturals_below_height w.carrier ambientDC
  have old : (ConstructiblePoint X)↓[ℒₛₑₜ] ⊧ pointedSentence := models_iff_pointed.mpr oldDC
  have next := (preserves pointedSentence ![]).mp (by simpa only [models_iff, Semiformula.Realize, ← Semiformula.Evalb.eq_1] using old)
  have empty : f ∘ (![] : Fin 0 → ConstructiblePoint X) = ![] := funext fun i => i.elim0
  rw [empty] at next
  exact ⟨(carrierPresentation_defines.iff ![D]).mp chartAt, models_iff_pointed.mp
    (by simpa only [models_iff, Semiformula.Realize, ← Semiformula.Evalb.eq_1] using next)⟩

/-- No new subsets of the image carrier after adjoining the canonical
diagonal restriction at the first limit of the finite I₀ iteration. -/
def NoNewDiagonalSubsets (V : Type) [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] : Prop :=
  ∀ {height κ W X U graph history square Y k : V} (w : Witness height κ W X U graph),
    OpenTuring.SetTheory.Rank.SuccClosed w.heightOrdinal.toOrdinal → (V↓[ℒₛₑₜ] ⊧ Axiom.choice) →
    square ∈ (X ×ˢ X) ^ X → range square = X ×ˢ X →
    znth history 0 = (⟨U,graph⟩ₖ : V) →
    (∀ i ∈ (ω : V), IterationState height W X (znth history i) ∧
      Advances X (znth history i) (znth history (SetTheory.succ i))) →
    LimitValueAt X history 0 X Y → IsTransitive Y →
    (∀ x, AmbientCollapsed X history x ↔ RelativeConstructible Y x) →
    letI := class_zf Y
    k ∈ (℘ (basePoint Y)).val ^ (℘ (basePoint Y)).val →
    (∀ x ∈ (℘ (basePoint Y)).val, ∀ y, At (fun a b : V => a ∈ b) k x y ↔ DiagonalAt X history x y) →
    ∀ a ⊆ Y, RelativeConstructible (extensionBase Y k) a → RelativeConstructible Y a

theorem rank_model_at_witness {height κ W X U graph : V} (w : Witness height κ W X U graph)
    (choice : V↓[ℒₛₑₜ] ⊧ Axiom.choice) (noNew : NoNewDiagonalSubsets V) :
    V↓[ℒₛₑₜ] ⊧* OpenTuring.SetTheory.Rank.rankChoiceTheory ∨ ∃ Y k : V,
      (ExtendedPoint Y k)↓[ℒₛₑₜ] ⊧* OpenTuring.SetTheory.Rank.rankChoiceTheory := by
  have ambientDC := pointed_of_choice choice
  rcases rank_or_limit_height w with rank | closed
  · exact .inl (rank_model ambientDC rank)
  let := class_zf X
  let C := basePoint X
  obtain ⟨q,fn,qOnto⟩ := RankStage.class_carrier_square C w.heightOrdinal.toOrdinal closed w.naturals_below_height w.carrier
  have pairs : q.val ∈ (X ×ˢ X) ^ X := by simpa only [class_product_val,C,basePoint] using (class_function_iff q C (C ×ˢ C)).mp fn
  have onto : range q.val = X ×ˢ X := (class_range_val q).symm.trans ((congrArg Subtype.val qOnto).trans (class_product_val C C))
  have clock := w.carrier_clock_of_choice choice pairs onto
  obtain ⟨history,_,_,start,each⟩ := w.iteration_history closed
  obtain ⟨Y,carrier,transitive,ident⟩ := w.first_limit_is_constructible closed clock pairs onto each zero_mem_ω
  let := class_zf Y
  obtain ⟨k,graphFn,edges,rank⟩ := w.first_limit_rank_extension closed clock pairs onto each start carrier ident
  have agreement := noNew w closed choice pairs onto start each carrier transitive ident graphFn edges
  obtain ⟨chart,dc⟩ := first_limit_choice w closed clock ambientDC pairs onto each carrier ident
  let := class_zf (extensionBase Y k)
  exact .inr ⟨Y,k,rank_model (extension_pointed_of_agreement transitive (graph_members_constructible graphFn) agreement chart dc) (rank agreement)⟩

theorem consistent_at_witness {height κ W X U graph : V} (w : Witness height κ W X U graph)
    (choice : V↓[ℒₛₑₜ] ⊧ Axiom.choice) (noNew : NoNewDiagonalSubsets V) :
    Consistent OpenTuring.SetTheory.Rank.rankChoiceTheory := by
  rcases rank_model_at_witness w choice noNew with here | ⟨Y,k,inner⟩
  · exact consistent_from_model here
  · exact consistent_from_model inner

/-- The ordinary ZFC + I₀ consistency assumption supplies the model
in which to perform the split; the arithmetic proof predicates do not
enter this direction. -/
theorem relative (noNew : ∀ (V : Type) [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙], NoNewDiagonalSubsets V) :
    Consistent OpenTuring.Theory.I0.zfcI0 → Consistent OpenTuring.SetTheory.Rank.rankChoiceTheory := by
  intro consistent
  by_contra failure
  apply consistent_iff_unprovable_bot.mp consistent
  apply SetTheory.complete.{0}
  intro V _ _ model
  let : V↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := models_of_subtheory (U := OpenTuring.Theory.I0.zfcI0) model
  have choice := model.models_set (show Axiom.choice ∈ OpenTuring.Theory.I0.zfcI0 from .inl (.inr rfl))
  have rank := model.models_set (show OpenTuring.Theory.I0.properUltrapowerSentence ∈ OpenTuring.Theory.I0.zfcI0 from .inr rfl)
  obtain ⟨_,_,_,_,_,_,w⟩ := models_iff_witness.mp rank
  exact False.elim (failure (consistent_at_witness w choice (noNew V)))

end OpenTuring.Theory.I0.Iteration.ForwardConsistency
