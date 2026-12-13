module
public import OpenTuring.Theory.I0.Iteration.Forcing.Rank.RankLanguage

@[expose] public section

open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory
namespace OpenTuring.SetTheory.Forcing.RankForcing
open OpenTuring.Theory.I0.Iteration
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Rank (cumulativeLevel mem_cumulativeLevel cumulativeLevel_mono)
open OpenTuring.SetTheory.Coding.AssignmentCode (Domain)

open InverseReflection (pairDef pair_defines pair_bounded ball_bound bex_bound bounded_set_absolute)

attribute [local instance] OpenTuring.Theory.I0.Iteration.stageSetStructure

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
local notation "Pt" => Domain (fun x y : V => x ∈ y)

/-- The powerset used by all comparison certificates fits below every
successor-closed level containing the name pool and forcing poset. -/
theorem pool_in_limit {S Q : V} (θ : Ordinal V) (closed : OpenTuring.SetTheory.Rank.SuccClosed θ)
    (hs : S ∈ cumulativeLevel θ.val) (hq : Q ∈ cumulativeLevel θ.val) :
    certificatePool S Q ∈ cumulativeLevel θ.val := by
  obtain ⟨a,ha,ss⟩ := (mem_cumulativeLevel θ).mp hs
  obtain ⟨b,hb,qs⟩ := (mem_cumulativeLevel θ).mp hq
  let α := (θ.ordinal.of_mem ha).toOrdinal
  let β := (θ.ordinal.of_mem hb).toOrdinal
  let δ := max α β
  have small : δ < θ := max_lt_iff.mpr ⟨ha,hb⟩
  have subS := subset_trans ss (cumulativeLevel_mono (le_max_left α β))
  have subQ := subset_trans qs (cumulativeLevel_mono (le_max_right α β))
  have fits := closed _ (closed _ (closed _ (closed _ (closed δ small))))
  exact (mem_cumulativeLevel θ).mpr ⟨_,fits,fun r hr => certificate_rank δ subS subQ (mem_power_iff.mp hr)⟩

def tripleShapeDef : SetTheorySemisentence 3 :=
  “p S Q. ∃ a ∈ S, ∃ b ∈ S, ∃ q ∈ Q, ∃ t ∈ p, ∃ u ∈ t, !pairDef p u q ∧ !pairDef u a b”

def subtableDef : SetTheorySemisentence 3 := “R S Q. ∀ p ∈ R, !tripleShapeDef p S Q”

def poolDef : SetTheorySemisentence 3 := “P S Q. ∀ R, R ∈ P ↔ !subtableDef R S Q”

private theorem tripleShape_defines : Defined (fun v : Fin 3 → V => v 0 ∈ ((v 1 ×ˢ v 1) ×ˢ v 2)) tripleShapeDef := by
  refine .mk fun v => ?_
  have reads : tripleShapeDef.Evalb v ↔ ∃ a ∈ v 1, ∃ b ∈ v 1, ∃ q ∈ v 2, ∃ t ∈ v 0,
      ∃ u ∈ t, v 0 = (⟨u,q⟩ₖ : V) ∧ u = (⟨a,b⟩ₖ : V) := by
    simp [tripleShapeDef,pair_defines.iff,Matrix.comp_vecCons',Function.comp_def,Matrix.vec_single_eq_const]
  apply reads.trans
  constructor
  · rintro ⟨a,ha,b,hb,q,hq,t,_,u,_,shape,same⟩
    exact mem_prod_iff.mpr ⟨_,kpair_mem_iff.mpr ⟨ha,hb⟩,q,hq,same ▸ shape⟩
  · intro hp
    obtain ⟨ab,hab,q,hq,shape⟩ := mem_prod_iff.mp hp
    obtain ⟨a,ha,b,hb,abEq⟩ := mem_prod_iff.mp hab
    subst ab
    exact ⟨a,ha,b,hb,q,hq,{(⟨a,b⟩ₖ : V)},by rw [shape]; simp [kpair],_,by simp,shape,rfl⟩

private theorem subtable_defines : Defined (fun v : Fin 3 → V => v 0 ⊆ (v 1 ×ˢ v 1) ×ˢ v 2) subtableDef :=
  .mk fun v => by simp [subtableDef,tripleShape_defines.iff,subset_def,Matrix.comp_vecCons',Function.comp_def,Matrix.vec_single_eq_const]

private theorem subtable_bounded : ℬ[∈, ℒₛₑₜ].Closure subtableDef := by
  have pair := pair_bounded
  have shape : ℬ[∈, ℒₛₑₜ].Closure tripleShapeDef := by
    unfold tripleShapeDef
    repeat' first | (solve | apply Bounding.Closure.rew; assumption) | apply bex_bound | apply Bounding.Closure.and
  unfold subtableDef
  exact ball_bound _ (shape.rew _)

theorem pool_in_stage_iff {D : V} (tr : IsTransitive D) (P S Q : Pt D)
    (inStage : certificatePool S.val Q.val ∈ D) :
    poolDef.Evalb ![P,S,Q] ↔ P.val = certificatePool S.val Q.val := by
  have sub (R : Pt D) : subtableDef.Eval ![R,S,Q] Empty.elim ↔ R.val ⊆ (S.val ×ˢ S.val) ×ˢ Q.val := by
    apply (bounded_set_absolute tr subtable_bounded ![R,S,Q]).trans
    simpa using (subtable_defines.iff ![R.val,S.val,Q.val])
  have localLaw : poolDef.Evalb ![P,S,Q] ↔ ∀ R : Pt D, R ∈ P ↔ R.val ⊆ (S.val ×ˢ S.val) ×ˢ Q.val := by
    have eq (R : Pt D) : subtableDef.Eval (R :> S :> fun _ : Fin 1 => Q) Empty.elim ↔ R.val ⊆ (S.val ×ˢ S.val) ×ˢ Q.val := by
      simpa only [Matrix.vec_single_eq_const] using sub R
    simp [poolDef,eq,Matrix.comp_vecCons',Function.comp_def,Matrix.vec_single_eq_const]
  rw [localLaw]
  constructor
  · intro law
    apply mem_ext_iff.mpr
    intro r
    constructor
    · intro member
      exact mem_power_iff.mpr ((law ⟨r,tr.transitive _ P.property r member⟩).mp member)
    · intro member
      exact (law ⟨r,tr.transitive _ inStage r member⟩).mpr (mem_power_iff.mp member)
  · rintro eq R
    change R.val ∈ P.val ↔ _
    rw [eq]
    exact mem_power_iff

end OpenTuring.SetTheory.Forcing.RankForcing
