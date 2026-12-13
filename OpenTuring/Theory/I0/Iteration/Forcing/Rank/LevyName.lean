module
public import OpenTuring.Theory.I0.Iteration.Choice.ChoiceForcingSmallRankNames
public import OpenTuring.SetTheory.Forcing.Rank.Canonical

public section

open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory
namespace OpenTuring.SetTheory.Forcing
open OpenTuring.Theory.I0.Iteration
open OpenTuring.SetTheory (MembershipEndEmbedding)
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.FirstOrder.MembershipFragment (Formula)
open OpenTuring.SetTheory.Rank (cumulativeLevel cumulativeLevelDef cumulativeLevel_defines mem_cumulativeLevel cumulativeLevel_mono)
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private def levyDef : SetTheorySemisentence 3 :=
  “P γ X. ∀ p, p ∈ P ↔ (∀ e ∈ p, ∃ i ∈ γ, ∃ x ∈ X, ∃ y ∈ x, ∃ k, !kpair.dfn k i x ∧ !kpair.dfn e k y) ∧
    !IsFunction.dfn p ∧ ∃ D, !domain.dfn D p ∧ ∃ α ∈ γ, ∃ f, !OpenTuring.SetTheory.Graphs.functionGraph f D α ∧ !range.dfn D f”

private theorem levy_formula (P γ X : V) : levyDef.Evalb ![P,γ,X] ↔ P = levy γ X := by
  have each (p : V) :
      ((∀ e ∈ p, ∃ i ∈ γ, ∃ x ∈ X, ∃ y ∈ x, e = (⟨(⟨i,x⟩ₖ : V),y⟩ₖ : V)) ∧
        IsFunction p ∧ SmallDomain γ (domain p)) ↔ p ∈ levy γ X := by
    rw [mem_levy]
    constructor
    · rintro ⟨respect,fn,small⟩
      refine ⟨?_,fn,small,?_⟩
      · intro e he
        obtain ⟨i,hi,x,hx,y,hy,rfl⟩ := respect e he
        exact mem_prod_iff.mpr ⟨_,mem_prod_iff.mpr ⟨i,hi,x,hx,rfl⟩,y,mem_sUnion_iff.mpr ⟨x,hx,hy⟩,rfl⟩
      · intro i x y h
        obtain ⟨a,_,b,_,c,hc,eq⟩ := respect _ h
        obtain ⟨key,rfl⟩ := kpair_inj eq
        exact (kpair_inj key).2.symm ▸ hc
    · rintro ⟨sub,fn,small,ok⟩
      refine ⟨fun e he => ?_,fn,small⟩
      obtain ⟨k,hk,y,_,rfl⟩ := mem_prod_iff.mp (sub e he)
      obtain ⟨i,hi,x,hx,rfl⟩ := mem_prod_iff.mp hk
      exact ⟨i,hi,x,hx,y,ok i x y he,rfl⟩
  rw [mem_ext_iff]
  simpa [levyDef,IsFunction.defined.iff,domain.defined.iff,OpenTuring.SetTheory.Graphs.functionGraph_defines.iff,
    range.defined.iff,kpair.defined.iff,SmallDomain,eq_comm (a := domain _),← each,Matrix.comp_vecCons',Function.comp_def,
    Matrix.vec_single_eq_const]

private def rankLevyDef : SetTheorySemisentence 3 :=
  “P γ δ. ∃ X, !cumulativeLevelDef X δ ∧ !levyDef P γ X”

def rankLevyExpr := OpenTuring.FirstOrder.MembershipFragment.lower rankLevyDef id Empty.elim

theorem rankLevy_eval (P γ δ : V) :
    rankLevyExpr.eval (· ∈ ·) ![P,γ,δ] ↔ P = levy γ (cumulativeLevel δ) := by
  have read : (OpenTuring.FirstOrder.MembershipFragment.lower rankLevyDef id Empty.elim).eval (· ∈ ·) ![P,γ,δ] ↔ rankLevyDef.Evalb ![P,γ,δ] := by
    simpa only [Semiformula.Evalb.eq_1,Function.comp_id,Empty.eq_elim] using
      OpenTuring.FirstOrder.MembershipFragment.lower_eval (V := V) rankLevyDef id Empty.elim ![P,γ,δ]
  change (OpenTuring.FirstOrder.MembershipFragment.lower rankLevyDef id Empty.elim).eval (· ∈ ·) ![P,γ,δ] ↔ _
  apply read.trans
  simpa [rankLevyDef,cumulativeLevel_defines.iff,Semiformula.Evalb.eq_1,Matrix.comp_vecCons',Function.comp_def,Matrix.vec_single_eq_const] using (levy_formula P γ (cumulativeLevel δ))

noncomputable def rankLevyName (Q o one γ δ : V) : V :=
  canonicalName (worksDef rankLevyExpr) ![Q,o,checkName one γ,checkName one δ]

theorem rankLevyName_isCanonical (Q o one γ δ : V) :
    rankLevyName Q o one γ δ = canonicalName (worksDef rankLevyExpr) ![Q,o,checkName one γ,checkName one δ] := by rfl

def rankLevyNameDef : SetTheorySemisentence 6 :=
  let select := canonicalNameDef (worksDef rankLevyExpr)
  “A Q o one γ δ. ∃ g d, !checksDef one γ g ∧ !checksDef one δ d ∧ !select A Q o g d”

theorem rankLevyName_defines : Defined (fun v : Fin 6 → V => v 0 = rankLevyName (v 1) (v 2) (v 3) (v 4) (v 5)) rankLevyNameDef := by
  have picks : Defined (fun v : Fin 5 → V => v 0 = canonicalName (worksDef rankLevyExpr) (fun i => v i.succ)) (canonicalNameDef (worksDef rankLevyExpr)) := by
    refine .mk fun v => ?_
    have eq : v 0 :> (fun i : Fin 4 => v i.succ) = v := by funext i; cases i using Fin.cases <;> rfl
    exact eq ▸ (canonicalName_iff (worksDef rankLevyExpr) (fun i : Fin 4 => v i.succ) (v 0)).symm
  refine .mk fun v => ?_
  simp [rankLevyNameDef,rankLevyName,checks_defines.iff,← checkName_iff,picks.iff,
    Matrix.comp_vecCons',Matrix.vec_single_eq_const,Function.comp_def]

variable {Q o one : V} (trans : ∀ a ∈ Q, ∀ b ∈ Q, ∀ c ∈ Q, Refines o a b → Refines o b c → Refines o a c)
variable (refl : ∀ p ∈ Q, Refines o p p) (inQ : one ∈ Q) (top : ∀ p ∈ Q, Refines o p one)

private theorem rank_levy_read (γ δ : V) (H : GroundGeneric Q (Refines o)) (a : GenericExtension trans H refl) :
    letI := generic_extension_zf trans H refl inQ top
    let N := genericNameModel trans H refl
    rankLevyExpr.eval (· ∈ ·) (a :> N.val ∘ ![checkName one γ,checkName one δ]) ↔
      a = levy (check trans H refl one γ) (cumulativeLevel (check trans H refl one δ)) := by
  letI := generic_extension_zf trans H refl inQ top
  let N := genericNameModel trans H refl
  have same : (a :> N.val ∘ ![checkName one γ,checkName one δ]) =
      ![a,check trans H refl one γ,check trans H refl one δ] := by funext i; fin_cases i <;> rfl
  dsimp only
  rw [same]
  exact rankLevy_eval _ _ _

/-- The collapse uses the cumulative rank of the current extension.
A single ground name presents this iterand over every initial generic. -/
theorem rank_levy_name [Countable V] (γ δ : V) (H : GroundGeneric Q (Refines o)) :
    letI := generic_extension_zf trans H refl inQ top
    (genericNameModel trans H refl).val (rankLevyName Q o one γ δ) =
      levy (check trans H refl one γ) (cumulativeLevel (check trans H refl one δ)) := by
  letI := generic_extension_zf trans H refl inQ top
  apply (rank_levy_read trans refl inQ top γ δ H _).mp
  apply canonical_unique_name trans refl rankLevyExpr ![checkName one γ,checkName one δ] _ H
  intro H
  letI := generic_extension_zf trans H refl inQ top
  exact ⟨_,(rank_levy_read trans refl inQ top γ δ H _).mpr rfl,
    fun a h => (rank_levy_read trans refl inQ top γ δ H a).mp h⟩

include trans refl inQ top in
/-- The canonical collapse name stays below any regular limit
containing the initial poset and strictly bounding the cutoff. -/
theorem rank_levy_name_small [Countable V] (γ δ θ : Ordinal V) (low : γ < δ) (below : δ < θ)
    (closed : OpenTuring.SetTheory.Rank.SuccClosed θ) (reg : RegularLength θ.val)
    (small : Q ∈ cumulativeLevel θ.val) :
    rankLevyName Q o one γ.val δ.val ∈ cumulativeLevel θ.val := by
  let α := δ.succ.succ.succ.succ.succ
  have αsmall : α < θ := closed _ (closed _ (closed _ (closed _ (closed _ below))))
  let A := rankLevyName Q o one γ.val δ.val
  let B := RankForcing.rankNames Q α.val
  let good (b p : V) := ForcesBelow Q o p (.mem 0 1 : Formula 2) ![b,A]
  have d : ℒₛₑₜ-relation[V] good := definable_below_pair (.mem 0 1 : Formula 2) Q o _ _ _
    (DefinableFunction.projection 1) (DefinableFunction.projection 0) (DefinableFunction.const A)
  let w := OpenTuring.SetTheory.Graphs.boundedRelationGraph B Q good d
  have Bsmall : B ∈ cumulativeLevel θ.val := RankForcing.rankNames_small θ closed reg small α αsmall
  have envelope := RankForcing.product_in_limit θ closed Bsmall small
  obtain ⟨b,hb,cap⟩ := (mem_cumulativeLevel θ).mp envelope
  let β := (θ.ordinal.of_mem hb).toOrdinal
  have wSmall : w ∈ cumulativeLevel β.succ.val := by
    rw [OpenTuring.SetTheory.Rank.level_succ,mem_power_iff]
    exact fun z hz => cap _ (OpenTuring.SetTheory.Graphs.mem_boundedRelationGraph.mp hz).1
  have names (H : GroundGeneric Q (Refines o)) :
      letI := generic_extension_zf trans H refl inQ top
      (genericNameModel trans H refl).val w = (genericNameModel trans H refl).val A := by
    letI := generic_extension_zf trans H refl inQ top
    let N := genericNameModel trans H refl
    let j := checkEmbedding trans H refl inQ top
    let g := (j.map_ordinal γ.val γ.ordinal).toOrdinal
    let d' := (j.map_ordinal δ.val δ.ordinal).toOrdinal
    have mappedα : j.toEmbedding α.val = d'.succ.succ.succ.succ.succ.val := by
      change j.toEmbedding (succ (succ (succ (succ (succ δ.val))))) = _
      simp only [j.map_succ]; rfl
    have cutRank (p : GenericExtension trans H refl) (hp : p ∈ levy g.val (cumulativeLevel d'.val)) :
        p ∈ cumulativeLevel (j.toEmbedding α.val) := by
      rw [mappedα,OpenTuring.SetTheory.Rank.level_succ,mem_power_iff]
      intro z hz
      obtain ⟨k,hk,y,hy,rfl⟩ := mem_prod_iff.mp ((mem_levy.mp hp).1 z hz)
      obtain ⟨i,hi,x,hx,rfl⟩ := mem_prod_iff.mp hk
      have ilow := d'.ordinal.toIsTransitive.transitive _ ((j.mem_iff _ _).mpr low) _ hi
      have key := RankForcing.ordered_pair_rank d' (OpenTuring.SetTheory.Rank.ordinal_subset_level d' i ilow) hx
      obtain ⟨u,hu,yu⟩ := mem_sUnion_iff.mp hy
      have yr := (OpenTuring.SetTheory.Rank.level_transitive d').transitive _ hu _ yu
      exact RankForcing.ordered_pair_rank d'.succ.succ key
        (cumulativeLevel_mono (d'.lt_succ.le.trans d'.succ.lt_succ.le) _ yr)
    have truth (x : V) : N.val x ∈ N.val A ↔ ∃ p, H.holds p ∧ good x p :=
      generic_below_truth trans refl H (.mem 0 1 : Formula 2) ![x,A]
    apply generic_extension_extensional trans H refl
    intro z
    constructor
    · intro hz
      obtain ⟨x,p,entry,hp,rfl⟩ := (N.members z w).mp hz
      exact (truth x).mpr ⟨p,hp,(OpenTuring.SetTheory.Graphs.boundedRelationGraph_reads.mp entry).2.2⟩
    · intro hz
      have r := cutRank z ((rank_levy_name trans refl inQ top γ.val δ.val H) ▸ hz)
      have level := RankForcing.rankNames_value trans H refl inQ top α
      obtain ⟨x,hx,val⟩ := (N.full_name B z).mp (level.symm ▸ r)
      obtain ⟨p,hp,yes⟩ := (truth x).mp (val.symm ▸ hz)
      exact (N.members z w).mpr ⟨x,p,OpenTuring.SetTheory.Graphs.boundedRelationGraph_reads.mpr ⟨hx,H.condition _ hp,yes⟩,hp,val⟩
  let v : Fin 2 → V := ![checkName one γ.val,checkName one δ.val]
  have works := works_of_generics trans refl rankLevyExpr v w fun H =>
    (rank_levy_read trans refl inQ top γ.val δ.val H _).mpr ((names H).trans (rank_levy_name trans refl inQ top γ.val δ.val H))
  have bound : A ⊆ cumulativeLevel β.succ.val :=
    canonicalName_subset_level (worksDef rankLevyExpr) (Q :> o :> v) β.succ wSmall works
  exact (mem_cumulativeLevel θ).mpr ⟨β.succ.val,closed _ hb,bound⟩

end OpenTuring.SetTheory.Forcing
