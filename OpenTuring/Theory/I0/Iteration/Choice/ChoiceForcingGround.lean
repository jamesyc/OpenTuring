module
public import OpenTuring.SetTheory.Classes.TransitiveClassStages
public import OpenTuring.SetTheory.Choice.CarrierPresentation
public import OpenTuring.Theory.I0.Iteration.Choice.ChoiceForcingHistory
public import OpenTuring.SetTheory.Classes.Coded.Choice
public import OpenTuring.Theory.I0.Iteration.Rank.OrdinalClosure

public section

open OpenTuring.SetTheory.Classes (RelativeConstructible base_in_class class_mem)

open OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Classes (TransitiveClass)
open OpenTuring.SetTheory.Classes (ConstructiblePoint basePoint class_zf)

namespace OpenTuring.SetTheory.RelativeHierarchy
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

open OpenTuring.SetTheory.Rank (cumulativeLevel cumulativeLevel_mono cumulativeLevel_covers)
open OpenTuring.SetTheory.Coding.SetAssignments (CodedElementary)
open OpenTuring.SetTheory.Coding.AssignmentCode (At)
open OpenTuring.SetTheory.RankStage OpenTuring.SetTheory.OrdinalChoice

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- History DC transfers to a constructible rank class at all heights
indexable inside its lower rank. -/
theorem rank_constructible_history (δ γ : Ordinal V) (limit : OpenTuring.SetTheory.Rank.SuccClosed δ)
    (naturals : (ω : V) ⊆ cumulativeLevel (δ : V)) (indices : (γ : V) ⊆ cumulativeLevel (δ : V))
    (dc : HistoryChoice (γ : V)) :
    let B := cumulativeLevel (δ.succ : V)
    letI := class_zf B
    HistoryChoice (⟨γ,OpenTuring.SetTheory.Classes.ordinal_in_class B γ⟩ : ConstructiblePoint B) := by
  let B := cumulativeLevel (δ.succ : V)
  letI := class_zf B
  let C := basePoint B
  let height : ConstructiblePoint B := ⟨γ,OpenTuring.SetTheory.Classes.ordinal_in_class B γ⟩
  let h := ((TransitiveClass.ordinal_iff height).mpr γ.ordinal).toOrdinal
  have chart := rank_carrier_presentation δ limit naturals (X := B) rfl
  refine history_choice_of_ordinal_covers h chart.populated (fun r populated total => ?_) chart.covers
  exact carrier_history_choice δ limit (base_in_class B) height C r γ.ordinal indices (subset_refl B) dc populated total

theorem limit_above (start : Ordinal V) : ∃ δ : Ordinal V, start < δ ∧ OpenTuring.SetTheory.Rank.SuccClosed δ := by
  let ωo := Ordinal.ω (V := V)
  have mono (a b : Ordinal V) (le : a ≤ b) : SetTheory.succ (a : V) ⊆ SetTheory.succ (b : V) := by
    intro x hx
    rcases mem_succ_iff.mp hx with rfl | early
    · rcases eq_or_lt_of_le le with rfl | lt
      · exact mem_succ_self _
      · exact mem_succ_iff.mpr (.inr lt)
    · exact mem_succ_iff.mpr (.inr (le x early))
  obtain ⟨δ,above,closed,_⟩ := OpenTuring.Theory.I0.Iteration.ordinal_closure_clock ωo start empty_mem_ω
    (fun _ h => ω_succ_closed h) SetTheory.succ (by definability) (fun a => a.succ.ordinal) mono
  exact ⟨δ,above,fun a ha => closed a ha⟩

/-- A constructible class over a sufficiently large rank sees the same
embedding graph and the same moved point. This only uses ZF. -/
theorem containing_rank_embedding (γ : Ordinal V) {code : V}
    (coded : CodedElementary (cumulativeLevel (γ.succ.succ : V)) code)
    (changes : ∃ z ∈ cumulativeLevel (γ.succ.succ : V), ¬At (· ∈ ·) code z z) :
    ∃ δ : Ordinal V, OpenTuring.SetTheory.Rank.SuccClosed δ ∧ (ω : V) ⊆ cumulativeLevel δ.val ∧
      γ.val ⊆ cumulativeLevel δ.val ∧
      let B := cumulativeLevel δ.succ.val
      letI := class_zf B
      let h : ConstructiblePoint B := ⟨γ,OpenTuring.SetTheory.Classes.ordinal_in_class B γ⟩
      let inner := ((TransitiveClass.ordinal_iff h).mpr γ.ordinal).toOrdinal
      let D := cumulativeLevel inner.succ.succ.val
      ∃ g : ConstructiblePoint B, CodedElementary D g ∧ ∃ z ∈ D, ¬At (· ∈ ·) g z z := by
  obtain ⟨ν,codeIn⟩ := cumulativeLevel_covers code
  let start := max ν γ.succ.succ
  obtain ⟨δ,above,limit⟩ := limit_above start
  have rankBelow : γ.succ.succ < δ := lt_of_le_of_lt (le_max_right ν γ.succ.succ) above
  have codeBelow : ν < δ := lt_of_le_of_lt (le_max_left ν γ.succ.succ) above
  have heightBelow : γ < δ := γ.lt_succ.trans (γ.succ.lt_succ.trans rankBelow)
  have indices : (γ : V) ⊆ cumulativeLevel (δ : V) :=
    subset_trans (show γ ≤ δ from le_of_lt heightBelow) (OpenTuring.SetTheory.Rank.ordinal_subset_level δ)
  have naturals := subset_trans (RankStatement.embedding_height_infinite γ coded changes) indices
  let B := cumulativeLevel (δ.succ : V)
  letI := class_zf B
  let C := basePoint B
  refine ⟨δ,limit,naturals,indices,?_⟩
  let h : ConstructiblePoint B := ⟨γ,OpenTuring.SetTheory.Classes.ordinal_in_class B γ⟩
  let inner := ((TransitiveClass.ordinal_iff h).mpr γ.ordinal).toOrdinal
  let g : ConstructiblePoint B := ⟨code,class_mem (base_in_class B) (cumulativeLevel_mono (le_of_lt (codeBelow.trans δ.lt_succ)) _ codeIn)⟩
  let D := cumulativeLevel (inner.succ.succ : ConstructiblePoint B)
  have named : (inner.succ.succ : ConstructiblePoint B) = (⟨γ.succ.succ,OpenTuring.SetTheory.Classes.ordinal_in_class B γ.succ.succ⟩ : ConstructiblePoint B) := by
    apply Subtype.ext
    simp only [Ordinal.succ_val,TransitiveClass.succ_val,inner,h]
    rfl
  have level : D.val = cumulativeLevel (γ.succ.succ : V) := by
    unfold D
    rw [named]
    exact TransitiveClass.cumulativeLevel_val δ.succ (base_in_class B) (OpenTuring.SetTheory.Classes.ordinal_in_class B) γ.succ.succ (le_of_lt (rankBelow.trans δ.lt_succ))
  have innerCoded : CodedElementary D g := class_codedElementary_of_ambient (level.symm ▸ coded)
  obtain ⟨z,hz,moved⟩ := changes
  have hz' : z ∈ D.val := level.symm ▸ hz
  let p : ConstructiblePoint B := ⟨z,class_mem D.property hz'⟩
  exact ⟨g,innerCoded,p,hz',
    fun eq => moved ((class_at_iff g p p).mp eq)⟩

/-- Choose a large successor of a limit rank as generating set. Its
constructible class contains the original embedding graph, still
satisfies the strengthened rank assertion, and has a single carrier
giving ordinal covers for every nonempty set. -/
theorem constructible_ground_of_strengthened (strong : V↓[ℒₛₑₜ] ⊧ strengthenedRank) :
    ∃ B : V, letI := class_zf B
      IsTransitive (basePoint B) ∧ (∀ z : ConstructiblePoint B, RelativeConstructible (basePoint B) z) ∧
      CarrierPresentation (basePoint B) ∧ (ConstructiblePoint B)↓[ℒₛₑₜ] ⊧ strengthenedRank := by
  obtain ⟨γ,code,choice,coded,changes⟩ := models_strengthened.mp strong
  obtain ⟨δ,limit,naturals,indices,copy⟩ := containing_rank_embedding γ coded changes
  let B := cumulativeLevel (δ.succ : V)
  letI := class_zf B
  let C := basePoint B
  have trans := OpenTuring.SetTheory.Rank.level_transitive δ.succ
  refine ⟨B,(TransitiveClass.transitive_iff C).mpr trans,fun z =>
    (TransitiveClass.constructible_iff C trans (OpenTuring.SetTheory.Classes.ordinal_in_class B) z).mpr z.property,
    rank_carrier_presentation δ limit naturals rfl,models_strengthened.mpr ?_⟩
  obtain ⟨g,elementary,moved⟩ := copy
  let h : ConstructiblePoint B := ⟨γ,OpenTuring.SetTheory.Classes.ordinal_in_class B γ⟩
  exact ⟨((TransitiveClass.ordinal_iff h).mpr γ.ordinal).toOrdinal,g,rank_constructible_history δ γ limit naturals indices choice,elementary,moved⟩

end OpenTuring.SetTheory.RelativeHierarchy
