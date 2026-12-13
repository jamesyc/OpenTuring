module
public import OpenTuring.SetTheory.Classes.Coded.MapOperations
public import OpenTuring.Theory.I0.Iteration.InverseReflection.Core
public import OpenTuring.Theory.I0.Iteration.Rank.PowerRestriction

public section

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory.Graphs (function_value_entry)

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.Theory.I0.Iteration.InverseReflection
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.FirstOrder.MembershipFragment (Elementary)
open OpenTuring.SetTheory.Coding.SetAssignments (CodedElementary codedElementaryDef codedElementary_defines)
open OpenTuring.SetTheory.Rank (cumulativeLevel cumulativeLevel_defines cumulativeLevelDef cumulativeLevel_mono mem_cumulativeLevel)
open OpenTuring.SetTheory.Graphs (functionGraph functionGraph_defines)
open OpenTuring.SetTheory.Graphs
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

@[expose] def RootWitness (D W upper β A image B lower k c : V) : Prop :=
  k ∈ D ^ D ∧ CodedElementary D k ∧ IsOrdinal c ∧ c ∈ upper ∧ β ∈ c ∧
    value k c ≠ c ∧ (∀ u ∈ c, value k u = u) ∧ (∀ x ∈ cumulativeLevel c, value k x = x) ∧
    value k A = image ∧ B ∈ range k ∧ (k ↾ W) ∈ D ∧ value k (k ↾ W) = lower ∧ value k c = upper

def rootWitnessDef : SetTheorySemisentence 10 :=
  “D W top beta a image b seed k c. !OpenTuring.SetTheory.Graphs.functionGraph k D D ∧ !codedElementaryDef D k ∧ !IsOrdinal.dfn c ∧
    c ∈ top ∧ beta ∈ c ∧ ¬!value.dfn c k c ∧ (∀ u ∈ c, !value.dfn u k u) ∧
    (∃ L, !cumulativeLevelDef L c ∧ ∀ x ∈ L, !value.dfn x k x) ∧
    !value.dfn image k a ∧ (∃ r, !range.dfn r k ∧ b ∈ r) ∧ ∃ low, !restrict.dfn low k W ∧ low ∈ D ∧ !value.dfn seed k low ∧ !value.dfn top k c”

theorem rootWitness_defines : Defined (fun v : Fin 10 → V => RootWitness (v 0) (v 1) (v 2) (v 3)
    (v 4) (v 5) (v 6) (v 7) (v 8) (v 9)) rootWitnessDef :=
  .mk fun v => by simp [rootWitnessDef,RootWitness,OpenTuring.SetTheory.Graphs.functionGraph_defines.iff,codedElementary_defines.iff,IsOrdinal.defined.iff,
    cumulativeLevel_defines.iff,value.defined.iff,range.defined.iff,restrict.defined.iff,Matrix.comp_vecCons',Function.comp_def,Matrix.vec_single_eq_const,eq_comm]

private def enrichedRootDef (extra : SetTheorySemisentence 3) : SetTheorySemisentence 9 :=
  “D W top beta a image b seed par. ∃ k c, !rootWitnessDef D W top beta a image b seed k c ∧ !extra k c par”

private theorem enrichedRoot_eval (extra : SetTheorySemisentence 3) (v : Fin 9 → V) : (enrichedRootDef extra).Evalb v ↔
    ∃ k c, RootWitness (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) k c ∧ extra.Evalb ![k,c,v 8] := by
  simp [enrichedRootDef,rootWitness_defines.iff,Semiformula.Evalb.eq_1,Matrix.comp_vecCons',Function.comp_def,Matrix.vec_single_eq_const]

/-- A set restriction of the elementary map lets internal ordinal
induction turn fixed ordinals below the critical point into fixed ranks. -/
theorem fixes_lower_rank {j : V → V} (elementary : Elementary (· ∈ ·) j)
    {D h : V} (κ : Ordinal V) (rankIn : cumulativeLevel κ.val ⊆ D) (reads : ∀ a ∈ D, value h a = j a)
    (fixed : ∀ u ∈ κ.val, j u = u) : ∀ x ∈ cumulativeLevel κ.val, value h x = x := by
  let P (a : V) := a ⊆ κ.val → ∀ x ∈ cumulativeLevel a, value h x = x
  have d : ℒₛₑₜ-predicate[V] P := by
    let law : SetTheorySemisentence 3 := “a bound h. !isSubsetOf a bound → ∃ r, !cumulativeLevelDef r a ∧ ∀ x ∈ r, !value.dfn x h x”
    let subst : Fin 3 → SetTheorySemiterm V 1 := ![#0,&κ.val,&h]
    refine ⟨(Rew.embSubsts subst) ▹ law,fun v => ?_⟩
    rw [Semiformula.eval_embSubsts]
    have env : Semiterm.val v id ∘ subst = ![v 0,κ.val,h] := by
      funext i; rcases (by decide : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2) i with rfl | rfl | rfl <;> rfl
    rw [env]
    simp [law,P,Subset.defined_isSubsetOf.iff,cumulativeLevel_defines.iff,value.defined.iff,eq_comm,
      Matrix.comp_vecCons',Function.comp_def,Matrix.vec_single_eq_const]
  have all : ∀ a : Ordinal V, P a.val := by
    apply transfinite_induction P d
    intro a ih aκ x hx
    obtain ⟨t,ta,small⟩ := (mem_cumulativeLevel a).mp hx
    let β := (a.ordinal.of_mem ta).toOrdinal
    have βκ : β < κ := aκ _ ta
    have same (y : V) (hy : y ∈ cumulativeLevel t) : j y = y :=
      (reads y (rankIn _ (cumulativeLevel_mono (le_of_lt βκ) _ hy))).symm.trans (ih β ta (le_of_lt βκ) y hy)
    have level : j (cumulativeLevel t) = cumulativeLevel t := by
      have e : j (cumulativeLevel t) = cumulativeLevel (j t) :=
        SetTheoryMap.preservesFunction elementary cumulativeLevel_defines ![t]
      rw [fixed t βκ] at e
      exact e
    have after : j x ⊆ cumulativeLevel t := by
      have e := (SetTheoryMap.relation elementary Subset.defined_isSubsetOf ![x,cumulativeLevel t]).mp small
      change j x ⊆ j (cumulativeLevel t) at e
      rwa [level] at e
    rw [reads x (rankIn _ (cumulativeLevel_mono (a := a) (b := κ) aκ _ hx))]
    apply mem_ext_iff.mpr
    intro y
    constructor
    · intro hy
      exact (elementary.mem_iff y x).mpr ((same y (after y hy)).symm ▸ hy)
    · intro hy
      exact same y (small y hy) ▸ (elementary.mem_iff y x).mp hy
  exact all κ (subset_refl _)

/-- Reflect the actual restriction of the elementary map. The original
restriction witnesses the image of the root assertion, so elementarity
supplies a root below the critical point in the original model. -/
theorem enriched_square_root {j : V → V} (elementary : Elementary (· ∈ ·) j)
    {D W h κ β A B : V} (dFixed : j D = D) (wFixed : j W = W)
    (fn : h ∈ D ^ D) (coded : CodedElementary D h) (reads : ∀ a ∈ D, value h a = j a)
    (lowerIn : (h ↾ W) ∈ D) (rankIn : cumulativeLevel κ ⊆ D) (ord : IsOrdinal κ) (critIn : κ ∈ D) (moves : κ ∈ j κ)
    (fixes : ∀ u ∈ κ, value h u = u ∧ j u = u) (below : β ∈ κ) (aIn : A ∈ D) (bIn : B ∈ D)
    (extra : SetTheorySemisentence 3) (par : V) (available : extra.Evalb ![h,κ,j par]) :
    ∃ k c, RootWitness D W κ β A (j A) B (h ↾ W) k c ∧ extra.Evalb ![k,c,par] := by
  let args : Fin 9 → V := ![D,W,κ,β,A,j A,B,h ↾ W,par]
  have reflect := SetTheoryMap.preserves elementary (enrichedRootDef extra) args
  apply (enrichedRoot_eval extra args).mp
  apply reflect.mpr
  apply (enrichedRoot_eval extra (j ∘ args)).mpr
  change ∃ k c, RootWitness (j D) (j W) (j κ) (j β) (j A) (j (j A)) (j B) (j (h ↾ W)) k c ∧ extra.Evalb ![k,c,j par]
  have nontrivial : value h κ ≠ κ := by
    rw [reads κ critIn]
    intro eq
    rw [eq] at moves
    exact mem_irrefl κ moves
  have jaIn : j A ∈ D := dFixed ▸ (elementary.mem_iff A D).mp aIn
  have jb := function_value_entry fn bIn
  rw [reads B bIn] at jb
  refine ⟨h,κ,?_,available⟩
  rw [dFixed,wFixed,(fixes β below).2]
  exact ⟨fn,coded,ord,moves,below,nontrivial,fun u hu => (fixes u hu).1,
    fixes_lower_rank elementary ord.toOrdinal rankIn reads (fun u hu => (fixes u hu).2),reads (j A) jaIn,mem_range_of_kpair_mem jb,lowerIn,reads _ lowerIn,reads _ critIn⟩

end OpenTuring.Theory.I0.Iteration.InverseReflection
