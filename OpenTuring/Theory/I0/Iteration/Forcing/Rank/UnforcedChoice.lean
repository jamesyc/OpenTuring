module
public import OpenTuring.Theory.I0.Iteration.InverseReflection.Choice
public import OpenTuring.Theory.I0.Iteration.Forcing.Rank.CarrierAgreement
public import OpenTuring.Theory.I0.Iteration.Forcing.Rank.DiagonalWitness
public import OpenTuring.Theory.I0.Iteration.Forcing.Rank.SecondStage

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
open OpenTuring.SetTheory (MembershipEndEmbedding)
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Coding.AssignmentCode (At)

open OpenTuring.SetTheory.Rank (cumulativeLevel cumulativeLevel_mono)
open OpenTuring.SetTheory.RankStage OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.RelativeHierarchy OpenTuring.Theory.I0.Iteration InverseReflection OpenTuring.SetTheory.OrdinalChoice
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] [Countable V]

omit [Countable V] in
theorem orbit_trace_of_rank {γ κ : Ordinal V} {T X U graph code s : V}
    (w : Witness γ.val κ.val T X U graph) (inside : s ∈ X)
    (trace : CriticalOrbit γ.val κ.val code s) (sup : ⋃ˢ range s = γ.val)
    (reads : ∀ x : ConstructiblePoint X, x.val ∈ X → ∀ y, At (fun a b : V => a ∈ b) code x.val y ↔ y = (w.classMap x).val) :
    OrbitTrace γ.val X U κ.val s := by
  let A := ConstructiblePoint X
  let C := basePoint X
  let seq : Seq s := ⟨IsFunction.of_mem trace.indexed,ω,domain_eq_of_mem_function trace.indexed,inferInstance⟩
  have len := seq.lh_eq_of (domain_eq_of_mem_function trace.indexed)
  have stages (n : V) (hn : n ∈ (ω : V)) := (mem_of_mem_functions trace.indexed (seq.znth (len.symm ▸ hn))).2
  have low : cumulativeLevel γ.val ⊆ X := w.carrier.symm ▸ cumulativeLevel_mono (le_of_lt γ.lt_succ)
  refine ⟨inside,seq,len,trace.starts,fun n hn => ?_,fun b hb => ?_⟩
  · have xIn := low _ (OpenTuring.SetTheory.Rank.ordinal_subset_level γ _ (stages n hn))
    let x : A := ⟨znth s n,class_mem C.property xIn⟩
    have eq := (reads x xIn _).mp (trace.follows n hn)
    exact ⟨stages n hn,trace.increasing n hn,eq.symm ▸ w.classMap_at x⟩
  · obtain ⟨β,hβ,bβ⟩ := mem_sUnion_iff.mp (sup.symm ▸ hb)
    obtain ⟨n,edge⟩ := mem_range_iff.mp hβ
    exact ⟨n,(mem_of_mem_functions trace.indexed edge).1,(seq.znth_eq_of_mem edge).symm ▸ bβ⟩

/-- If no smaller length fails in the rank, the normalized ambient model
already has choice through the embedding height. Reflection first yields
each critical length on the carrier. The orbit then supplies the cofinal
clock, and carrier covers give choice on arbitrary sets. -/
theorem choice_at_unforced_rank {γ κ : Ordinal V} {T X U graph code s : V}
    (w : Witness γ.val κ.val T X U graph) (closed : OpenTuring.SetTheory.Rank.SuccClosed γ)
    (dc : OpenTuring.SetTheory.Choice.PointedDC V) (inside : s ∈ X)
    (trace : CriticalOrbit γ.val κ.val code s) (sup : ⋃ˢ range s = γ.val)
    (reads : ∀ x : ConstructiblePoint X, x.val ∈ X → ∀ y, At (fun a b : V => a ∈ b) code x.val y ↔ y = (w.classMap x).val)
    (agree : ∀ a ⊆ X, RelativeConstructible X a)
    (covers : ∀ S : V, IsNonempty S → OrdinalCover X S)
    (short : ∀ α δ : Ordinal V, α < γ → δ < γ → HistoryChoiceOn α.val (℘ (cumulativeLevel δ.val))) :
    HistoryChoice γ.val := by
  let A := ConstructiblePoint X
  letI := class_zf X
  let C := basePoint X
  let e : MembershipEndEmbedding A V :=
    { toFun := Subtype.val
      inj' := Subtype.val_injective
      mem_image := fun y x => ⟨fun hy => ⟨⟨y,class_mem x.property hy⟩,hy,rfl⟩,fun ⟨_,hy,eq⟩ => eq.symm ▸ hy⟩ }
  let H : A := ⟨γ,OpenTuring.SetTheory.Classes.ordinal_in_class X γ⟩
  let h := ((TransitiveClass.ordinal_iff H).mpr γ.ordinal).toOrdinal
  let seq : Seq s := ⟨IsFunction.of_mem trace.indexed,ω,domain_eq_of_mem_function trace.indexed,inferInstance⟩
  have len := seq.lh_eq_of (domain_eq_of_mem_function trace.indexed)
  have stages (n : V) (hn : n ∈ (ω : V)) := (mem_of_mem_functions trace.indexed (seq.znth (len.symm ▸ hn))).2
  have low : cumulativeLevel γ.val ⊆ X := w.carrier.symm ▸ cumulativeLevel_mono (le_of_lt γ.lt_succ)
  have clock := orbit_trace_of_rank w inside trace sup reads
  obtain ⟨seqA,lenA,orbit⟩ := class_orbit_of_trace w clock
  have innerDC := rank_constructible_pointed γ closed w.naturals_below_height w.carrier dc
  have present : RelativeConstructible X (cumulativeLevel γ.succ.val) := w.carrier ▸ base_in_class X
  have ranks (a : Ordinal V) (le : a ≤ γ.succ) := TransitiveClass.cumulativeLevel_val γ.succ present (OpenTuring.SetTheory.Classes.ordinal_in_class X) a le
  have lev : (cumulativeLevel h.val).val = cumulativeLevel γ.val := ranks γ γ.lt_succ.le
  have Cpow : C = ℘ (cumulativeLevel h.val) := by
    rw [← OpenTuring.SetTheory.Rank.level_succ h]
    have idx : h.succ.val = (⟨γ.succ,OpenTuring.SetTheory.Classes.ordinal_in_class X γ.succ⟩ : A) := Subtype.ext (TransitiveClass.succ_val H)
    exact Subtype.ext (w.carrier.trans ((idx.symm ▸ ranks γ.succ le_rfl).symm))
  have powers : e.toEmbedding (℘ (cumulativeLevel h.val)) = ℘ (cumulativeLevel γ.val) :=
    (congrArg (fun x : A => x.val) Cpow).symm.trans (w.carrier.trans (OpenTuring.SetTheory.Rank.level_succ γ))
  have within : OpenTuring.SetTheory.Rank.SuccClosed h := by
    intro a ah
    let ord : Ordinal V := ⟨a.val.val,(TransitiveClass.ordinal_iff a.val).mp a.ordinal⟩
    change (succ a.val).val ∈ γ.val
    rw [TransitiveClass.succ_val]
    have lowOrd : a.val.val ∈ γ.val := Ordinal.lt_def.mp ah
    exact Ordinal.lt_def.mp (closed ord (Ordinal.lt_def.mpr lowOrd))
  obtain ⟨q,fn,onto⟩ := class_carrier_square C γ closed w.naturals_below_height w.carrier
  apply trace.history_choice sup dc
  intro n hn
  let α := (γ.ordinal.of_mem (stages n hn)).toOrdinal
  let a : A := ⟨α,OpenTuring.SetTheory.Classes.ordinal_in_class X α⟩
  let α' := ((TransitiveClass.ordinal_iff a).mpr α.ordinal).toOrdinal
  have aH : α' < h := stages n hn
  have localChoice := w.history_choice_below_height closed innerDC _ a inside orbit seqA lenA aH
    (fun δ dh _ _ => lower_power_history_choice γ closed present α' δ (stages n hn) dh
      (short α ((TransitiveClass.ordinal_iff δ.val).mp δ.ordinal).toOrdinal (stages n hn) dh))
  have carrierChoice : HistoryChoiceOn α.val (℘ (cumulativeLevel γ.val)) := by
    apply e.carrier_history_choice_of_agreement h α' γ α rfl within closed
      (subset_trans (h.ordinal.toIsTransitive.transitive _ aH) (OpenTuring.SetTheory.Rank.ordinal_subset_level h)) lev powers
      (fun z sub => ⟨⟨z,agree z ((congrArg (fun t : A => z ⊆ t.val) Cpow).mpr sub)⟩,rfl⟩)
      (Cpow ▸ fn) (Cpow ▸ onto) (Cpow ▸ localChoice)
  have pop : IsNonempty X := ⟨_,low _ (w.naturals_below_height _ zero_mem_ω)⟩
  exact history_choice_of_ordinal_covers α pop ((w.carrier.trans (OpenTuring.SetTheory.Rank.level_succ γ)).symm ▸ carrierChoice) covers

/-- Discharge the branch in which the bounded rank carriers already
have choice at all shorter lengths. The resulting ZFC + I₀ model
preserves the arithmetic of the normalized source. -/
theorem DiagonalGround.target_if_rank_has_choice {Y k : V} (d : DiagonalGround Y k) :
    letI := class_zf (extensionBase Y k)
    let B := ExtendedPoint Y k
    ∃ h : Ordinal B, cumulativeLevel h.succ.val = (⟨Y,extension_has_base Y k⟩ : B) ∧
      ((∀ α δ : Ordinal B, α < h → δ < h → HistoryChoiceOn α.val (℘ (cumulativeLevel δ.val))) →
        ∃ (M : Type) (_ : Nonempty M) (structureM : SetStructure M), letI := structureM
          M↓[ℒₛₑₜ] ⊧* OpenTuring.Theory.I0.zfcI0 ∧ ∀ φ : ArithmeticSentence,
            B↓[ℒₛₑₜ] ⊧ OpenTuring.OmegaInterpretation.arithmeticTranslation.translate φ ↔
            M↓[ℒₛₑₜ] ⊧ OpenTuring.OmegaInterpretation.arithmeticTranslation.translate φ) := by
  letI := class_zf Y
  letI := class_zf (extensionBase Y k)
  let B := ExtendedPoint Y k
  let C : B := ⟨Y,extension_has_base Y k⟩
  let code : B := ⟨k,extension_has_parameter Y k⟩
  obtain ⟨⟨γ,κ,level,closed,coded,moved,proper⟩⟩ := d.proper_witness
  obtain ⟨w,v,inside,orbit,sup,reads⟩ := proper
  have rank : cumulativeLevel γ.succ.val = C := level
  have dc := OpenTuring.SetTheory.Choice.models_iff_pointed.mp (d.model.models_set
    (show OpenTuring.SetTheory.Choice.pointedSentence ∈ OpenTuring.SetTheory.Rank.rankChoiceTheory from .inr (.inl rfl)))
  have chart := extension_carrier_presentation d.transitive (ForwardConsistency.graph_members_constructible d.graph) d.presentation
  have agree : ∀ a ⊆ C, RelativeConstructible C a := d.internal_subsets
  refine ⟨γ,rank,fun ready => ?_⟩
  have long := choice_at_unforced_rank (γ := γ) (κ := κ) w closed dc inside orbit sup reads
    (rank.symm ▸ agree) (rank.symm ▸ chart.covers) ready
  exact target_of_strengthened_rank (models_strengthened.mpr ⟨γ,code,long,coded,moved⟩)

end OpenTuring.SetTheory.Forcing
