module
public import OpenTuring.SetTheory.Choice.CodedOrdinalCover
public import OpenTuring.SetTheory.Choice.CoveredSuccessors
public import OpenTuring.SetTheory.Choice.OrdinalHistories
public import OpenTuring.SetTheory.Rank.CarrierHistories

public section


open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory.Graphs (function_value_entry)

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.Theory.I0.Iteration.InverseReflection
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.RelativeHierarchy
open OpenTuring.SetTheory.Coding.SetAssignments (at_iff_mem_kpair)
open OpenTuring.SetTheory.Rank (cumulativeLevel)
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

@[expose] def PrefixAgreement (W i u v : V) : Prop :=
  ∀ t ∈ i, ∀ w ∈ W, ((⟨w,t⟩ₖ : V) ∈ u ↔ (⟨w,t⟩ₖ : V) ∈ v)

@[expose] def TableMove (W C r i u a : V) : Prop :=
  ∃ v ∈ C, (⟨⟨i,v⟩ₖ,a⟩ₖ : V) ∈ r ∧ PrefixAgreement W i u v

@[expose] def TableRow (W u i a : V) : Prop :=
  ∀ w ∈ W, w ∈ a ↔ (⟨w,i⟩ₖ : V) ∈ u

@[expose] def SolvesTable (W C γ r : V) : Prop :=
  (∀ i ∈ γ, ∀ u ∈ C, ∃ a ∈ C, TableMove W C r i u a) →
    ∃ u ∈ C, ∀ i ∈ γ, ∃ a ∈ C, TableRow W u i a ∧ TableMove W C r i u a

private noncomputable def row (W u i : V) := boundedPreimage W u ({i} : V)

private theorem row_mem {W u i w : V} : w ∈ row W u i ↔ w ∈ W ∧ (⟨w,i⟩ₖ : V) ∈ u := by
  simp [row,mem_boundedPreimage_at,at_iff_mem_kpair]

private theorem row_bound (W u i : V) : row W u i ∈ ℘ W :=
  mem_power_iff.mpr (fun _ h => (row_mem.mp h).1)

private theorem row_iff {W u i a : V} (small : a ∈ ℘ W) : TableRow W u i a ↔ a = row W u i := by
  constructor
  · intro h
    apply mem_ext_iff.mpr
    intro w
    rw [row_mem]
    exact ⟨fun e => ⟨mem_power_iff.mp small _ e,(h _ (mem_power_iff.mp small _ e)).mp e⟩,fun ⟨hw,e⟩ => (h _ hw).mpr e⟩
  · rintro rfl w hw
    exact row_mem.trans (and_iff_right hw)

private theorem rowDefined (W u : V) : ℒₛₑₜ-function₁[V] (row W u) := by unfold row; definability

private noncomputable def history (W u i : V) := functionGraphOver i (row W u) (rowDefined W u)

private theorem history_fn (W u i : V) : history W u i ∈ (℘ W) ^ i :=
  functionGraphOver_function _ _ _ _ (fun t _ => row_bound W u t)

private theorem history_read (W u : V) {i t : V} (ht : t ∈ i) :
    value (history W u i) t = row W u t := by
  letI := IsFunction.of_mem (history_fn W u i)
  exact value_of_entry ((functionGraphOver_apply _ _ _ _ _).mpr ⟨ht,rfl⟩)

private theorem graph_ext {i C f g : V} (ff : f ∈ C ^ i) (gf : g ∈ C ^ i)
    (same : ∀ t ∈ i, value f t = value g t) : f = g := by
  letI := IsFunction.of_mem ff
  letI := IsFunction.of_mem gf
  apply mem_ext_iff.mpr
  intro p
  constructor
  · intro hp
    obtain ⟨t,ht,a,_,rfl⟩ := mem_prod_iff.mp (subset_prod_of_mem_function ff p hp)
    exact (same t ht ▸ value_of_entry hp : value g t = a) ▸ function_value_entry gf ht
  · intro hp
    obtain ⟨t,ht,a,_,rfl⟩ := mem_prod_iff.mp (subset_prod_of_mem_function gf p hp)
    exact ((same t ht).trans (value_of_entry hp)) ▸ function_value_entry ff ht

private theorem prefix_iff {W i u v : V} : PrefixAgreement W i u v ↔ history W u i = history W v i := by
  constructor
  · intro h
    apply graph_ext (history_fn W u i) (history_fn W v i)
    intro t ht
    rw [history_read W u ht,history_read W v ht]
    exact mem_ext_iff.mpr fun w => row_mem.trans ((and_congr_right fun hw => h t ht w hw).trans row_mem.symm)
  · intro eq t ht w hw
    have same : row W u t = row W v t := (history_read W u ht).symm.trans
      ((congrArg (fun f => value f t) eq).trans (history_read W v ht))
    exact ⟨fun found => (row_mem.mp (show w ∈ row W v t from same ▸ row_mem.mpr ⟨hw,found⟩)).2,
      fun found => (row_mem.mp (show w ∈ row W u t from same.symm ▸ row_mem.mpr ⟨hw,found⟩)).2⟩

private theorem history_restrict {W u i t : V} (ti : t ⊆ i) : (SetTheory.restrict (history W u i) t) = history W u t := by
  apply mem_ext_iff.mpr
  intro p
  constructor
  · intro hp
    obtain ⟨e,n,hn,a,rfl⟩ := mem_restrict_iff.mp hp
    exact (functionGraphOver_apply _ _ _ _ _).mpr ⟨hn,((functionGraphOver_apply _ _ _ _ _).mp e).2⟩
  · intro hp
    obtain ⟨n,hn,rfl⟩ := (mem_functionGraphOver _ _ _ _).mp hp
    exact kpair_mem_restrict_iff.mpr ⟨(functionGraphOver_apply _ _ _ _ _).mpr ⟨ti n hn,rfl⟩,hn⟩

private theorem encode_history (height : Ordinal V) (closed : OpenTuring.SetTheory.Rank.SuccClosed height) {i f : V}
    (fits : i ⊆ cumulativeLevel height.val) (fn : f ∈ (℘ (cumulativeLevel height.val)) ^ i) :
    ∃ u ∈ ℘ (cumulativeLevel height.val), history (cumulativeLevel height.val) u i = f := by
  let W := cumulativeLevel height.val
  let u := membershipTable W f
  refine ⟨u,mem_power_iff.mpr (membershipTable_subset W f),graph_ext (history_fn W u i) fn (fun t ht => ?_)⟩
  rw [history_read W u ht]
  exact decode_row height closed fits ((OpenTuring.SetTheory.Rank.level_succ height).symm ▸ fn) (function_value_entry fn ht)

private theorem history_definable (W : V) : ℒₛₑₜ-function₂[V] (history W) := by
  let F := fun c i : V => row W c i
  have defF : ℒₛₑₜ-function₂[V] F := by unfold F row; definability
  let _ := parameterGraph_definable F defF
  have swap : (ℒₛₑₜ).DefinableFunction (fun v : Fin 2 → V => parameterGraph F defF (v 1) (v 0)) :=
    DefinableFunction₂.comp (F := parameterGraph F defF) (DefinableFunction.projection (1 : Fin 2)) (DefinableFunction.projection (0 : Fin 2))
  have eq : (fun v : Fin 2 → V => parameterGraph F defF (v 1) (v 0)) = fun v => history W (v 0) (v 1) := by
    funext v
    exact mem_ext_iff.mpr fun p => (mem_parameterGraph _ _ _ _ p).trans (mem_functionGraphOver _ _ _ p).symm
  change (ℒₛₑₜ).DefinableFunction (fun v : Fin 2 → V => history W (v 0) (v 1))
  rw [← eq]
  exact swap

theorem solves_table_of_history_choice (height γ : Ordinal V) (closed : OpenTuring.SetTheory.Rank.SuccClosed height)
    (fits : γ.val ⊆ cumulativeLevel height.val) (dc : OrdinalChoice.HistoryChoiceOn γ.val (℘ (cumulativeLevel height.val)))
    (r : V) : SolvesTable (cumulativeLevel height.val) (℘ (cumulativeLevel height.val)) γ.val r := by
  let W := cumulativeLevel height.val
  let C := ℘ W
  have fit {i : V} (hi : i ∈ γ.val) := subset_trans (γ.ordinal.toIsTransitive.transitive _ hi) fits
  have defH := history_definable W
  have moveDef (r : V) : ℒₛₑₜ-relation₃[V] (TableMove W C r) := by
    unfold TableMove PrefixAgreement
    definability
  intro total
  let R (f a : V) := ∃ i ∈ γ.val, ∃ u ∈ C, f = history W u i ∧ TableMove W C r i u a
  have defR : ℒₛₑₜ-relation[V] R := by have := moveDef r; unfold R; definability
  let g := boundedRelationGraph (historySpace γ.val C) C R defR
  have serial (i : V) (hi : i ∈ γ.val) (f : V) (fn : f ∈ C ^ i) : ∃ a ∈ C, OpenTuring.SetTheory.Coding.AssignmentCode.At (fun x y : V => x ∈ y) g f a := by
    obtain ⟨u,hu,eq⟩ := encode_history height closed (fit hi) fn
    obtain ⟨a,ha,ok⟩ := total i hi u hu
    exact ⟨a,ha,(at_iff_mem_kpair _ _ _).mpr (boundedRelationGraph_reads.mpr ⟨mem_historySpace.mpr ⟨i,hi,fn⟩,ha,i,hi,u,hu,eq.symm,ok⟩)⟩
  obtain ⟨f,fn,branch⟩ := dc g ⟨∅,mem_power_iff.mpr (empty_subset _)⟩ serial
  obtain ⟨u,hu,eq⟩ := encode_history height closed fits fn
  subst f
  refine ⟨u,hu,fun i hi => ⟨row W u i,row_bound W u i,(row_iff (row_bound W u i)).mpr rfl,?_⟩⟩
  have hit := branch i hi _ ((at_iff_mem_kpair _ _ _).mpr ((functionGraphOver_apply _ _ _ _ _).mpr ⟨hi,rfl⟩))
  obtain ⟨j,hj,v,hv,same,code,hCode,entry,compare⟩ := (boundedRelationGraph_reads.mp ((at_iff_mem_kpair _ _ _).mp hit)).2.2
  rw [history_restrict (γ.ordinal.toIsTransitive.transitive _ hi)] at same
  have ij := congrArg domain same
  rw [domain_eq_of_mem_function (history_fn W u i),domain_eq_of_mem_function (history_fn W v j)] at ij
  subst j
  exact ⟨code,hCode,entry,prefix_iff.mpr (same.trans (prefix_iff.mp compare))⟩

/-- A carrier history rule fails precisely when an internally coded rule
on membership tables fails. All quantifiers testing seriality or testing
a completed branch are bounded by γ, the carrier, or the lower rank. -/
theorem history_choice_iff_bounded_tables (height γ : Ordinal V) (closed : OpenTuring.SetTheory.Rank.SuccClosed height)
    (fits : γ.val ⊆ cumulativeLevel height.val) :
    let W := cumulativeLevel height.val
    OrdinalChoice.HistoryChoiceOn γ.val (℘ W) ↔ ∀ r ⊆ (γ.val ×ˢ ℘ W) ×ˢ ℘ W, SolvesTable W (℘ W) γ.val r := by
  let W := cumulativeLevel height.val
  let C := ℘ W
  have fit {i : V} (hi : i ∈ γ.val) := subset_trans (γ.ordinal.toIsTransitive.transitive _ hi) fits
  have defH := history_definable W
  constructor
  · exact fun dc r _ => solves_table_of_history_choice height γ closed fits dc r
  · intro tables r _ total
    let predicate (p a : V) := (⟨history W (kpair.π₂ p) (kpair.π₁ p),a⟩ₖ : V) ∈ r
    have defR : ℒₛₑₜ-relation[V] predicate := by unfold predicate; definability
    let g := boundedRelationGraph (γ.val ×ˢ C) C predicate defR
    have lookup {i u a : V} (hi : i ∈ γ.val) (hu : u ∈ C) (ha : a ∈ C) :
        TableMove W C g i u a ↔ (⟨history W u i,a⟩ₖ : V) ∈ r := by
      constructor
      · rintro ⟨v,_,entry,compare⟩
        have e := (boundedRelationGraph_reads.mp entry).2.2
        simpa only [predicate,kpair.π₂_kpair,kpair.π₁_kpair,← prefix_iff.mp compare] using e
      · intro e
        refine ⟨u,hu,boundedRelationGraph_reads.mpr ⟨mem_prod_iff.mpr ⟨i,hi,u,hu,rfl⟩,ha,?_⟩,prefix_iff.mpr rfl⟩
        simpa only [predicate,kpair.π₂_kpair,kpair.π₁_kpair] using e
    have serial (i : V) (hi : i ∈ γ.val) (u : V) (hu : u ∈ C) : ∃ a ∈ C, TableMove W C g i u a := by
      obtain ⟨a,ha,edge⟩ := total i hi _ (history_fn W u i)
      exact ⟨a,ha,(lookup hi hu ha).mpr ((at_iff_mem_kpair _ _ _).mp edge)⟩
    obtain ⟨u,hu,branch⟩ := tables g (fun _ h => (mem_boundedRelationGraph.mp h).1) serial
    refine ⟨history W u γ.val,history_fn W u γ.val,fun i hi a hat => ?_⟩
    obtain ⟨v,hv,atV,ok⟩ := branch i hi
    have eq := ((functionGraphOver_apply _ _ _ _ _).mp ((at_iff_mem_kpair _ _ _).mp hat)).2
    apply (at_iff_mem_kpair _ _ _).mpr
    rw [history_restrict (γ.ordinal.toIsTransitive.transitive _ hi),eq,← (row_iff hv).mp atV]
    exact (lookup hi hu hv).mp ok

end OpenTuring.Theory.I0.Iteration.InverseReflection
