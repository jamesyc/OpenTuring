module
public import OpenTuring.SetTheory.Rank.FoundationRankMap
public import OpenTuring.SetTheory.Classes.RelativeConstructibleStages

/-! Reduction of a nontrivial rank embedding to one at a successor-closed base. -/
@[expose] public section

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory.Rank (cumulativeLevel cumulativeLevel_defines cumulativeLevel_mono)

namespace OpenTuring.Theory.I0

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Classes OpenTuring.SetTheory.Rank

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem graphMap_fixes_powerset {D R g : V} (shape : D = ℘ R)
    (transitive : IsTransitive D) (fn : g ∈ D ^ D) (elementary : PreservesSatisfaction D D g)
    (all : ∀ x ∈ R, ⟨x, x⟩ₖ ∈ g) : ∀ p ∈ D, ⟨p, p⟩ₖ ∈ g := by
  have rIn : R ∈ D := shape.symm ▸ mem_power_iff.mpr (subset_refl _)
  intro p hp
  let a : StagePoint D := ⟨p, hp⟩
  let b := graphMap fn a
  have same : b.val = p := by
    apply mem_ext_iff.mpr
    intro x
    have reflects (hx : x ∈ R) : x ∈ p ↔ x ∈ b.val := by
      let q : StagePoint D := ⟨x, transitive.transitive R rIn x hx⟩
      have qFixed : (graphMap fn q).val = x :=
        (exists_unique_of_mem_function fn x q.property).unique (graphMap_entry fn q) (all x hx)
      have law := graphMap_elementary fn elementary “x p. x ∈ p” ![q, a]
      change x ∈ p ↔ (graphMap fn q).val ∈ b.val at law
      rwa [qFixed] at law
    exact ⟨fun h => (reflects (mem_power_iff.mp (shape ▸ b.property) x h)).mpr h,
      fun h => (reflects (mem_power_iff.mp (shape ▸ hp) x h)).mp h⟩
  simpa only [b, same] using graphMap_entry fn a

private theorem restrict_nontrivial (γ : Ordinal V) {g : V}
    (fn : g ∈ cumulativeLevel γ.succ.succ.val ^ cumulativeLevel γ.succ.succ.val)
    (elementary : PreservesSatisfaction (cumulativeLevel γ.succ.succ.val) (cumulativeLevel γ.succ.succ.val) g)
    (moved : ∃ p ∈ cumulativeLevel γ.succ.succ.val, ⟨p,p⟩ₖ ∉ g) :
    let X := cumulativeLevel γ.succ.val
    ∃ h ∈ X ^ X, PreservesSatisfaction X X h ∧ ∃ p ∈ X, ⟨p,p⟩ₖ ∉ h := by
  dsimp only
  let X := cumulativeLevel γ.succ.val
  let D := cumulativeLevel γ.succ.succ.val
  have shape : D = ℘ X := OpenTuring.SetTheory.Rank.level_succ γ.succ
  have inD : X ∈ D := shape.symm ▸ mem_power_iff.mpr (subset_refl _)
  have fixed : ⟨X, X⟩ₖ ∈ g := by
    have entry := graphMap_entry fn ⟨X, inD⟩
    rw [graphMap_fixes_previous_level γ fn elementary inD] at entry
    exact entry
  obtain ⟨h, hFn, lookup, hElem⟩ := fixed_transitive_restriction fn elementary
    (OpenTuring.SetTheory.Rank.level_transitive γ.succ.succ) (OpenTuring.SetTheory.Rank.level_transitive γ.succ.succ) (OpenTuring.SetTheory.Rank.level_transitive γ.succ) inD fixed
  refine ⟨h, hFn, hElem, ?_⟩
  by_contra no
  have all : ∀ x ∈ X, ⟨x,x⟩ₖ ∈ g := by
    intro x hx
    by_contra n
    exact no ⟨x, hx, fun edge => n ((lookup x hx x).mp edge)⟩
  obtain ⟨p, hp, ne⟩ := moved
  exact ne (graphMap_fixes_powerset shape (OpenTuring.SetTheory.Rank.level_transitive γ.succ.succ) fn elementary all p hp)

private def RankWitness (γ : V) : Prop :=
  ∃ j, let D := cumulativeLevel (succ (succ γ))
    j ∈ D ^ D ∧ PreservesSatisfaction D D j ∧ ∃ p ∈ D, ⟨p,p⟩ₖ ∉ j

private theorem rankWitness_definable : ℒₛₑₜ-predicate[V] RankWitness := by
  have levels := (cumulativeLevel_defines (V := V)).to_definable
  have edges := (edge_defines (V := V)).to_definable
  have sat := (preservesSatisfaction_defines (V := V)).to_definable
  unfold RankWitness
  definability

/-- The least ordinal base for an internally coded nontrivial
double-successor rank embedding is closed under successors. -/
theorem rank_embedding_at_least_closed (h : V↓[ℒₛₑₜ] ⊧ rankEmbeddingSentence) :
    ∃ γ : Ordinal V, (∀ α < γ, α.succ < γ) ∧
      (let D := cumulativeLevel γ.succ.succ.val
       ∃ g ∈ D ^ D, PreservesSatisfaction D D g ∧ ∃ p ∈ D, ⟨p,p⟩ₖ ∉ g) ∧
      ∀ δ : Ordinal V, δ < γ →
        let D := cumulativeLevel δ.succ.succ.val
        ∀ g ∈ D ^ D, PreservesSatisfaction D D g → ∀ p ∈ D, ⟨p,p⟩ₖ ∈ g := by
  obtain ⟨γ, ⟨g, fn, elementary, moved⟩, least⟩ :=
    exists_minimal RankWitness rankWitness_definable (models_rank_embedding_iff.mp h)
  refine ⟨γ, ?_, ⟨g, fn, elementary, moved⟩, ?_⟩
  · intro α before
    by_contra notLt
    have le : α.succ ≤ γ := by
      intro x hx
      rcases mem_succ_iff.mp hx with rfl | old
      · exact before
      · exact γ.ordinal.toIsTransitive.transitive α.val before x old
    have eq : α.succ = γ := le_antisymm le (le_of_not_gt notLt)
    subst γ
    exact (not_le_of_gt before) (least α (restrict_nontrivial α.succ fn elementary moved))
  · intro δ before
    dsimp only
    intro g fn elementary p hp
    by_contra moved
    exact (not_le_of_gt before) (least δ ⟨g, fn, elementary, p, hp, moved⟩)

/-- The lower coded rank graph is nontrivial and recovers carrier
elements as inverse images along the seed. -/
theorem rank_seed_recovers (γ : Ordinal V) (closed : ∀ α < γ, α.succ < γ)
    {g : V} (fn : g ∈ cumulativeLevel γ.succ.succ.val ^ cumulativeLevel γ.succ.succ.val)
    (elementary : PreservesSatisfaction (cumulativeLevel γ.succ.succ.val) (cumulativeLevel γ.succ.succ.val) g)
    (moved : ∃ p ∈ cumulativeLevel γ.succ.succ.val, ⟨p,p⟩ₖ ∉ g) :
    let W := cumulativeLevel γ.val
    let X := cumulativeLevel γ.succ.val
    ∃ seed ∈ X, seed ∈ W ^ W ∧ PreservesSatisfaction W W seed ∧
      (∃ p ∈ W, ⟨p,p⟩ₖ ∉ seed) ∧
      (∀ x ∈ W, ∀ y, ⟨x,y⟩ₖ ∈ seed ↔ ⟨x,y⟩ₖ ∈ g) ∧
      ∀ a ∈ X, ∀ b, ⟨a,b⟩ₖ ∈ g →
        ∀ x, x ∈ a ↔ x ∈ W ∧ ∃ y ∈ b, ⟨x,y⟩ₖ ∈ seed := by
  dsimp only
  let W := cumulativeLevel γ.val
  let X := cumulativeLevel γ.succ.val
  let D := cumulativeLevel γ.succ.succ.val
  have wx : W ⊆ X := cumulativeLevel_mono (le_of_lt γ.lt_succ)
  have xd : X ⊆ D := cumulativeLevel_mono (le_of_lt γ.succ.lt_succ)
  obtain ⟨seed, inside, seedFn, seedElem, lookup⟩ := rank_map_seed γ closed fn elementary
  refine ⟨seed, inside, seedFn, seedElem, ?_, lookup, ?_⟩
  · by_contra no
    have allW : ∀ x ∈ W, ⟨x,x⟩ₖ ∈ g := by
      intro x hx
      by_contra h
      exact no ⟨x, hx, fun entry => h ((lookup x hx x).mp entry)⟩
    have shape : D = ℘ X := OpenTuring.SetTheory.Rank.level_succ γ.succ
    have inD : X ∈ D := shape.symm ▸ mem_power_iff.mpr (subset_refl _)
    have fixed : ⟨X,X⟩ₖ ∈ g := by
      have entry := graphMap_entry fn ⟨X,inD⟩
      rw [graphMap_fixes_previous_level γ fn elementary inD] at entry
      exact entry
    obtain ⟨k, kFn, entry, kElem⟩ := fixed_transitive_restriction fn elementary
      (OpenTuring.SetTheory.Rank.level_transitive γ.succ.succ) (OpenTuring.SetTheory.Rank.level_transitive γ.succ.succ) (OpenTuring.SetTheory.Rank.level_transitive γ.succ) inD fixed
    have allX : ∀ x ∈ X, ⟨x,x⟩ₖ ∈ k :=
      graphMap_fixes_powerset (OpenTuring.SetTheory.Rank.level_succ γ) (OpenTuring.SetTheory.Rank.level_transitive γ.succ) kFn kElem
        fun x hx => (entry x (wx x hx) x).mpr (allW x hx)
    obtain ⟨z, hz, miss⟩ := moved
    exact miss (graphMap_fixes_powerset shape (OpenTuring.SetTheory.Rank.level_transitive γ.succ.succ) fn elementary
      (fun x hx => (entry x hx x).mp (allX x hx)) z hz)
  · intro a ha b atB x
    let p : StagePoint D := ⟨a, xd a ha⟩
    have reflects (hx : x ∈ W) {y : V} (atY : ⟨x,y⟩ₖ ∈ seed) : x ∈ a ↔ y ∈ b := by
      let q : StagePoint D := ⟨x, xd x (wx x hx)⟩
      have law := graphMap_elementary fn elementary “x a. x ∈ a” ![q,p]
      change x ∈ a ↔ (graphMap fn q).val ∈ (graphMap fn p).val at law
      have qb := (exists_unique_of_mem_function fn x q.property).unique
        (graphMap_entry fn q) ((lookup x hx y).mp atY)
      have pb := (exists_unique_of_mem_function fn a p.property).unique (graphMap_entry fn p) atB
      rwa [qb,pb] at law
    constructor
    · intro hx
      have aSub : a ⊆ W := mem_power_iff.mp (by rw [← OpenTuring.SetTheory.Rank.level_succ γ]; exact ha)
      have xW := aSub x hx
      obtain ⟨y, _, atY⟩ := exists_of_mem_function seedFn x xW
      exact ⟨xW, y, (reflects xW atY).mp hx, atY⟩
    · rintro ⟨hx, y, hy, entry⟩
      exact (reflects hx entry).mpr hy

set_option maxHeartbeats 800000 in
/-- A successor-closed ordinal has even finite tail zero. -/
theorem even_of_succ_closed (γ : Ordinal V) (closed : ∀ α < γ, α.succ < γ) :
    evenOrdinalDef.Evalb ![(γ : V)] := by
  have empty : Defined (fun x : Fin 1 → V => x 0 = ∅) isEmpty := by
    refine .mk fun x => ?_
    simpa [isEmpty, SetTheory.IsEmpty] using (isEmpty_iff_eq_empty (x := x 0))
  have reading : evenOrdinalDef.Evalb ![(γ : V)] ↔
      IsOrdinal (γ : V) ∧ ∃ w n chain zero base : V, w = (ω : V) ∧ n ∈ w ∧ zero = ∅ ∧
        Seq chain ∧ lh chain = SetTheory.succ n ∧ base = znth chain zero ∧
        (γ : V) = znth chain n ∧ IsOrdinal base ∧ (∀ a ∈ base, ∃ b ∈ base, a ∈ b) ∧
        ∀ i ∈ n, ∃ a b : V, a = znth chain i ∧ b = znth chain (SetTheory.succ i) ∧
          b = SetTheory.succ (SetTheory.succ a) := by
    simp [evenOrdinalDef, Semiformula.eval_nestFormulae, Semiformula.eval_nestFormulaeFunc, IsOrdinal.defined.iff,
      ω.defined.iff, empty.iff, seq.defined.iff, lh.defined.iff, succ.defined.iff, znth.defined.iff,
      Semiterm.val_bvar,
      LogicalConnective.HomClass.map_and, LogicalConnective.HomClass.map_imply,
      LogicalConnective.Prop.arrow_eq, Matrix.vecForall_iff, Matrix.vec_single_eq_const,
      Function.comp_def, Fin.forall_fin_succ, eq_comm]
    intro _
    constructor
    · rintro ⟨n, hn, trace, seq, length, ends, ord, limit, moves⟩
      exact ⟨n, hn, trace, seq, length, ends, ord, limit, fun i hi => moves i hi _ _ _ rfl rfl rfl⟩
    · rintro ⟨n, hn, trace, seq, length, ends, ord, limit, moves⟩
      refine ⟨n, hn, trace, seq, length, ends, ord, limit, fun i hi a b j atA atB atJ => ?_⟩
      subst a
      subst b
      subst j
      exact moves i hi
  let chain : V := !⟦(γ : V)⟧
  have seq : Seq chain := singleton_seq _
  have value : (γ : V) = znth chain (∅ : V) :=
    (seq.znth_eq_of_mem ((mem_singleton_seq_iff _ _).mpr rfl)).symm
  refine reading.mpr ⟨γ.ordinal, ω, ∅, chain, ∅, (γ : V), rfl, empty_mem_ω, rfl, seq, ?_,
    value, value, γ.ordinal, ?_, fun i hi => (not_mem_empty hi).elim⟩
  · simp [chain]
  · intro a ha
    let α := (IsOrdinal.of_mem ha).toOrdinal
    exact ⟨α.succ, closed α ha, mem_succ_self a⟩


private def ordinalPart : SetTheorySemisentence 2 :=
  “h W. ∀ x, x ∈ h ↔ x ∈ W ∧ !IsOrdinal.dfn x”

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
private theorem ordinalPart_eval {D : V} (transitive : IsTransitive D) (h W : StagePoint D) :
    ordinalPart.Evalb ![h,W] ↔ ∀ x : StagePoint D, x.val ∈ h.val ↔ x.val ∈ W.val ∧ IsOrdinal x.val := by
  have ord (x : StagePoint D) : IsOrdinal x ↔ IsOrdinal x.val := by
    have stage : IsOrdinal.dfn.Evalb ![x] ↔ IsOrdinal x := by simp [IsOrdinal.defined.iff]
    exact stage.symm.trans (ordinal_in_transitive_iff transitive x)
  simp [ordinalPart, ord, -Subtype.forall]
  rfl

/-- The rank graph fixes its ordinal height, which is the ordinal part
of the fixed lower cumulative rank. -/
theorem rank_graph_fixes_height (γ : Ordinal V) {g : V}
    (fn : g ∈ cumulativeLevel γ.succ.succ.val ^ cumulativeLevel γ.succ.succ.val)
    (elementary : PreservesSatisfaction (cumulativeLevel γ.succ.succ.val) (cumulativeLevel γ.succ.succ.val) g) :
    γ.val ∈ cumulativeLevel γ.succ.val ∧ ⟨γ.val,γ.val⟩ₖ ∈ g := by
  let D := cumulativeLevel γ.succ.succ.val
  let X := cumulativeLevel γ.succ.val
  let W := cumulativeLevel γ.val
  have tr : IsTransitive D := OpenTuring.SetTheory.Rank.level_transitive γ.succ.succ
  have xd : X ⊆ D := cumulativeLevel_mono (le_of_lt γ.succ.lt_succ)
  have xShape : X = ℘ W := OpenTuring.SetTheory.Rank.level_succ γ
  have dShape : D = ℘ X := OpenTuring.SetTheory.Rank.level_succ γ.succ
  have inX : γ.val ∈ X := xShape.symm ▸ mem_power_iff.mpr (OpenTuring.SetTheory.Rank.ordinal_subset_level γ)
  let h : StagePoint D := ⟨γ.val, xd _ inX⟩
  let c : StagePoint D := ⟨X, dShape.symm ▸ mem_power_iff.mpr (subset_refl X)⟩
  let w : StagePoint D := ⟨W, xd _ (xShape.symm ▸ mem_power_iff.mpr (subset_refl W))⟩
  have union : W = ⋃ˢ X := by
    change cumulativeLevel γ.val = ⋃ˢ cumulativeLevel γ.succ.val
    rw [OpenTuring.SetTheory.Rank.level_succ, union_powerset]
  have fixed := graphMap_fixes_union tr fn elementary w c union
    (graphMap_fixes_previous_level γ fn elementary c.property)
  have law := graphMap_elementary fn elementary ordinalPart ![h,w]
  have args : graphMap fn ∘ (![h,w] : Fin 2 → StagePoint D) = ![graphMap fn h,w] := by
    rw [Matrix.fun_eq_vec_two (graphMap fn ∘ _)]
    exact congrArg (fun a => ![graphMap fn h,a]) fixed
  rw [args, ordinalPart_eval tr, ordinalPart_eval tr] at law
  have reads (a : V) : a ∈ γ.val ↔ a ∈ W ∧ IsOrdinal a :=
    ⟨fun ha => ⟨OpenTuring.SetTheory.Rank.ordinal_subset_level γ a ha, γ.ordinal.of_mem ha⟩,
      fun ⟨ha, ord⟩ => (OpenTuring.SetTheory.Rank.ordinal_mem_level_iff ord.toOrdinal γ).mp ha⟩
  have mapped := law.mp fun p => reads p.val
  have equal : (graphMap fn h).val = γ.val := by
    apply mem_ext_iff.mpr
    intro x
    constructor
    · intro hx
      let p : StagePoint D := ⟨x, tr.transitive _ (graphMap fn h).property x hx⟩
      exact (reads x).mpr ((mapped p).mp hx)
    · intro hx
      have r := (reads x).mp hx
      let p : StagePoint D := ⟨x, tr.transitive W w.property x r.1⟩
      exact (mapped p).mpr r
  have edge := graphMap_entry fn h
  rw [equal] at edge
  exact ⟨inX, edge⟩

end OpenTuring.Theory.I0
