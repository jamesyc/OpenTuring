module
public import OpenTuring.SetTheory.Forcing.Rank.ClosedChoiceHistories

@[expose] public section

open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory.Graphs (function_value_entry)

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.SetTheory.Forcing.ClosedChoice
open OpenTuring.SetTheory
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.OrdinalChoice OpenTuring.SetTheory.Graphs
open OpenTuring.SetTheory.Coding.SetAssignments (at_iff_mem_kpair)
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

local notation "labels" => projectHistory kpair.π₂ kpair.π₂.definable
local notation "conditions" => projectHistory kpair.π₁ kpair.π₁.definable

private theorem good_def (height s : V) (step : V → V → Prop) (defStep : ℒₛₑₜ-relation[V] step) :
    ℒₛₑₜ-predicate[V] (fun a => a ∈ height → step (s ↾ a) (value s a)) := by
  have prior : (ℒₛₑₜ).Definable (fun v : Fin 1 → V => v 0 ∈ height) :=
    DefinableRel.comp (P := Membership.mem) (DefinableFunction.const height) (DefinableFunction.projection 0)
  exact prior.imp (DefinableRel.comp (P := step)
    (DefinableFunction₂.comp (F := SetTheory.restrict) (DefinableFunction.const s) (DefinableFunction.projection 0))
    (DefinableFunction₂.comp (F := value) (DefinableFunction.const s) (DefinableFunction.projection 0)))

set_option maxHeartbeats 650000 in
/-- If each ground prefix admits a stronger condition supporting some
successor, ground DC chooses conditions and labels simultaneously.
One final lower bound supports every edge of the resulting branch. -/
theorem fuse {Q order B p : V} (γ : Ordinal V) (hp : p ∈ Q) (pop : IsNonempty B)
    (dc : HistoryChoice γ.val) (closed : ClosedThrough Q order γ)
    (trans : ∀ a ∈ Q, ∀ b ∈ Q, ∀ c ∈ Q, Refines order a b → Refines order b c → Refines order a c)
    (R : V → V → V → Prop) (defined : ℒₛₑₜ-relation₃[V] R)
    (mono : ∀ h x q t : V, t ∈ Q → Refines order t q → R h x q → R h x t)
    (dense : ∀ i ∈ γ.val, ∀ h ∈ B ^ i, ∀ q ∈ Q, Refines order q p → ∃ t ∈ Q, Refines order t q ∧ ∃ x ∈ B, R h x t) :
    ∃ t ∈ Q, Refines order t p ∧ ∃ g ∈ B ^ γ.val, ∀ i ∈ γ.val, R (g ↾ i) (value g i) t := by
  let A := Q ×ˢ B
  let before (s q : V) := Refines order q p ∧ ∀ k ∈ domain s, Refines order q (kpair.π₁ (value s k))
  let step (s z : V) := before s (kpair.π₁ z) ∧ R (labels s) (kpair.π₂ z) (kpair.π₁ z)
  have stepDef : ℒₛₑₜ-relation[V] step := by
    have d := projectHistory_definable (V := V) kpair.π₂ kpair.π₂.definable
    unfold step before Refines
    definability
  obtain ⟨seed,hseed⟩ := pop.nonempty
  let first := (⟨p,seed⟩ₖ : V)
  have firstIn : first ∈ A := kpair_mem_iff.mpr ⟨hp,hseed⟩
  let rule (s z : V) := step s z ∨ (¬(∃ y ∈ A, step s y)) ∧ z = first
  have inSet : (ℒₛₑₜ).Definable (fun e : Fin 2 → V => e 0 ∈ A) :=
    DefinableRel.comp (P := Membership.mem) (DefinableFunction.const A) (DefinableFunction.projection 0)
  have existsStep : ℒₛₑₜ-predicate[V] (fun s => ∃ z ∈ A, step s z) :=
    Definable.exs (R := fun e z => z ∈ A ∧ step (e 0) z) (inSet.and (stepDef.retraction ![1,0]))
  have firstEq : (ℒₛₑₜ).Definable (fun e : Fin 2 → V => e 1 = first) :=
    DefinableRel.comp (P := Eq) (DefinableFunction.projection 1) (DefinableFunction.const first)
  have dRule : ℒₛₑₜ-relation[V] rule := stepDef.or ((existsStep.not.retraction ![0]).and firstEq)
  let graph := boundedRelationGraph (historySpace γ.val A) A rule dRule
  have serial (i : V) (hi : i ∈ γ.val) (s : V) (fn : s ∈ A ^ i) :
      ∃ z ∈ A, OpenTuring.SetTheory.Coding.AssignmentCode.At (fun a b : V => a ∈ b) graph s z := by
    have accept {z} (inside : z ∈ A) (eligible : rule s z) :=
      (at_iff_mem_kpair graph s z).mpr (boundedRelationGraph_reads.mpr ⟨mem_historySpace.mpr ⟨i,hi,fn⟩,inside,eligible⟩)
    by_cases h : ∃ z ∈ A, step s z
    · obtain ⟨z,hz,ok⟩ := h
      exact ⟨z,hz,accept hz (.inl ok)⟩
    · exact ⟨first,firstIn,accept firstIn (.inr ⟨h,rfl⟩)⟩
  obtain ⟨s,fn,branch⟩ := dc A graph ⟨_,firstIn⟩ serial
  have fstBound : ∀ z ∈ A, kpair.π₁ z ∈ Q := fun _ => fst_mem
  have sndBound : ∀ z ∈ A, kpair.π₂ z ∈ B := fun _ => snd_mem
  have cfn := project_fn (d := kpair.π₁.definable) fn fstBound
  have gfn := project_fn (d := kpair.π₂.definable) fn sndBound
  have inA (i : V) (hi : i ∈ γ.val) := (mem_of_mem_functions fn (function_value_entry fn hi)).2
  have cres {i : V} (hi : i ∈ γ.val) := project_at (d := kpair.π₁.definable) fn fstBound hi
  have good : ∀ α : Ordinal V, α.val ∈ γ.val → step (s ↾ α.val) (value s α.val) := by
    let P (a : V) := a ∈ γ.val → step (s ↾ a) (value s a)
    have dP : ℒₛₑₜ-predicate[V] P := good_def γ.val s step stepDef
    apply transfinite_induction P dP
    intro α prev hi
    have sub : α.val ⊆ γ.val := γ.ordinal.toIsTransitive.transitive _ hi
    have prevFn := restriction_fn fn sub
    have prevDomain := domain_eq_of_mem_function prevFn
    have condFn := restriction_fn cfn sub
    have chain : ∀ i ∈ α.val, Refines order (value (SetTheory.restrict (conditions s) α.val) i) p ∧
        ∀ k ∈ i, Refines order (value (SetTheory.restrict (conditions s) α.val) i) (value (SetTheory.restrict (conditions s) α.val) k) := by
      intro i early
      have allI := sub i early
      have prior : step (s ↾ i) (value s i) := prev (α.ordinal.of_mem early).toOrdinal early allI
      have lower := prior.1
      rw [restricted_value cfn sub early,cres allI]
      refine ⟨lower.1,fun k hk => ?_⟩
      have kIn := α.ordinal.toIsTransitive.transitive i early k hk
      rw [restricted_value cfn sub kIn,cres (sub k kIn)]
      have subI := γ.ordinal.toIsTransitive.transitive i allI
      have domI := domain_eq_of_mem_function (restriction_fn fn subI)
      simpa only [restricted_value fn subI hk] using lower.2 k (domI.symm ▸ hk)
    obtain ⟨u,hu,up,all⟩ := closed p hp α (le_of_lt hi) _ condFn chain
    have lab := project_fn (d := kpair.π₂.definable) prevFn sndBound
    obtain ⟨t,ht,tu,x,hx,r⟩ := dense α.val hi _ lab u hu up
    have candidate : step (s ↾ α.val) (⟨t,x⟩ₖ : V) := by
      simp only [step,before,kpair.π₁_kpair,kpair.π₂_kpair,prevDomain]
      refine ⟨⟨trans t ht u hu p hp tu up,fun k hk => ?_⟩,r⟩
      have small := sub k hk
      rw [restricted_value fn sub hk]
      exact trans t ht u hu _ (fstBound _ (inA k small)) tu
        (by simpa only [restricted_value cfn sub hk,cres small] using all k hk)
    have chosen := (boundedRelationGraph_reads.mp ((at_iff_mem_kpair _ _ _).mp
      (branch α.val hi _ ((at_iff_mem_kpair _ _ _).mpr (function_value_entry fn hi))))).2.2
    exact chosen.resolve_right fun fallback => fallback.1 ⟨_,kpair_mem_iff.mpr ⟨ht,hx⟩,candidate⟩
  have atTime (i : V) (hi : i ∈ γ.val) : step (s ↾ i) (value s i) := good (γ.ordinal.of_mem hi).toOrdinal hi
  have chain : ∀ i ∈ γ.val, Refines order (value (conditions s) i) p ∧
      ∀ k ∈ i, Refines order (value (conditions s) i) (value (conditions s) k) := by
    intro i hi
    have current := (atTime i hi).1
    rw [cres hi]
    refine ⟨current.1,fun k hk => ?_⟩
    have sub := γ.ordinal.toIsTransitive.transitive i hi
    have dom := domain_eq_of_mem_function (restriction_fn fn sub)
    rw [cres (sub k hk)]
    simpa only [restricted_value fn sub hk] using current.2 k (dom.symm ▸ hk)
  obtain ⟨t,ht,tp,lower⟩ := closed p hp γ le_rfl _ cfn chain
  refine ⟨t,ht,tp,labels s,gfn,fun i hi => ?_⟩
  have hit := (atTime i hi).2
  rw [← project_restrict fn sndBound (γ.ordinal.toIsTransitive.transitive i hi),
    project_at fn sndBound hi]
  exact mono _ _ _ _ ht (by simpa only [cres hi] using lower i hi) hit

end OpenTuring.SetTheory.Forcing.ClosedChoice
